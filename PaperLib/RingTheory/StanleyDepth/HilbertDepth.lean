module

public import PaperLib.RingTheory.StanleyDepth.GradedRetract

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Hilbert Depth, $\mathbb{Z}$-Graded Stanley Depth, and Fundamental Bounds

Hilbert decompositions `IsHilbertDecomposition`, Hilbert depth `decompHilbertDepth`,
$\mathbb{Z}$-graded Hilbert depth $\mathrm{hdepth}_1$ (`zHilbertDepth`), multigraded Hilbert
depth $\mathrm{hdepth}_n$ (`multigradedHilbertDepth`), retract-based $\mathbb{Z}$-graded
Stanley depth $\mathrm{sdepth}_1$ (`zStanleyDepth`), the fundamental inequalities
$\mathrm{sdepth}_1 \le \mathrm{hdepth}_1$, $\mathrm{sdepth}_n \le \mathrm{hdepth}_n$, and
$\mathrm{hdepth}_n \le \mathrm{hdepth}_1$, exact evaluations on polynomial rings and residue
fields, and concrete non-coordinate $\mathbb{Q}[X_0, X_1]$ witnesses.

## Main declarations

- `MvPolynomial.IsHilbertDecomposition`, `MvPolynomial.IsHilbertDecomposition.finrank_eq_sum`,
  `MvPolynomial.decompHilbertDepth`, `MvPolynomial.decompHilbertDepth_eq_iInf`,
  `MvPolynomial.zHilbertDepth`, `MvPolynomial.multigradedHilbertDepth`: Hilbert decompositions,
  Hilbert depth $\mathrm{hdepth}_1$ and $\mathrm{hdepth}_n$, invariance, shift-invariance, and
  cardinality upper bound.
- `MvPolynomial.retractStanleyEval`, `MvPolynomial.retractStanleySubspace`,
  `MvPolynomial.IsRetractStanleyGenerator`, `MvPolynomial.IsRetractStanleyDecomposition`,
  `MvPolynomial.retractStanleyDepth`, `MvPolynomial.IsZStanleyGenerator`,
  `MvPolynomial.IsZStanleyDecomposition`, `MvPolynomial.zStanleyDepth`,
  `MvPolynomial.multigradedRetractStanleyDepth`: retract-based Stanley decompositions and depths.
- `MvPolynomial.zStanleyDepth_le_zHilbertDepth`,
  `MvPolynomial.multigradedRetractStanleyDepth_eq_stanleyDepth`,
  `MvPolynomial.stanleyDepth_le_multigradedHilbertDepth`,
  `MvPolynomial.multigradedHilbertDepth_le_zHilbertDepth_coarsen`: fundamental comparison
  inequalities and retract-based recovery of `stanleyDepth`.
- `MvPolynomial.zHilbertDepth_self`, `MvPolynomial.multigradedHilbertDepth_self`,
  `MvPolynomial.zHilbertDepth_quotient_coordVarIdeal_univ`,
  `MvPolynomial.multigradedHilbertDepth_quotient_coordVarIdeal_univ`,
  `MvPolynomial.diagonalZRetract`, `MvPolynomial.zRank_diagonalZRetract`,
  `MvPolynomial.mvPolyGradedDepth_diagonalZRetract`,
  `MvPolynomial.not_exists_multigradedRetract_eq_diagonalZRetract`: exact evaluations and
  concrete $\mathbb{Q}[X_0, X_1]$ witnesses.

## References

* Adrian Popescu, *An algorithm to compute the Hilbert depth*, arXiv:1307.6084 (2013) (source
  licensed under CC-PDDC).
-/

@[expose] public section

open DirectSum
open scoped Pointwise

namespace MvPolynomial

/-! ### 1. Hilbert decompositions and Hilbert depths -/

section HilbertDepth
universe u v w

/-- `(ρ, s)` is a $G$-graded Hilbert decomposition of `(M, ℳ)` if `M ≃ₗ[K] ∀ i : Fin r,
(ρ i).RetractModule` carrying `ℳ g` onto `∀ i, (ρ i).piece (g - s i)`. -/
def IsHilbertDecomposition {K : Type u} {σ : Type v} {G : Type*} {M : Type w}
    [CommRing K] [AddCommGroup G] [AddCommGroup M] [Module K M]
    (ℛ : G → Submodule K (MvPolynomial σ K)) (ℳ : G → Submodule K M)
    {r : ℕ} (ρ : Fin r → GradedAlgRetract ℛ) (s : Fin r → G) : Prop :=
  ∃ e : M ≃ₗ[K] (∀ i : Fin r, (ρ i).RetractModule),
    ∀ (g : G) (x : M), x ∈ ℳ g ↔ ∀ i : Fin r, e x i ∈ (ρ i).piece (g - s i)

/-- Definitional unfolding of `MvPolynomial.IsHilbertDecomposition`. -/
lemma isHilbertDecomposition_def {K : Type u} {σ : Type v} {G : Type*} {M : Type w}
    [CommRing K] [AddCommGroup G] [AddCommGroup M] [Module K M]
    (ℛ : G → Submodule K (MvPolynomial σ K)) (ℳ : G → Submodule K M)
    {r : ℕ} (ρ : Fin r → GradedAlgRetract ℛ) (s : Fin r → G) :
    IsHilbertDecomposition ℛ ℳ ρ s =
      (∃ e : M ≃ₗ[K] (∀ i : Fin r, (ρ i).RetractModule),
        ∀ (g : G) (x : M), x ∈ ℳ g ↔ ∀ i : Fin r, e x i ∈ (ρ i).piece (g - s i)) := rfl

@[simp, grind =] theorem isHilbertDecomposition_iff {K : Type u} {σ : Type v} {G : Type*}
    {M : Type w} [CommRing K] [AddCommGroup G] [AddCommGroup M] [Module K M]
    {ℛ : G → Submodule K (MvPolynomial σ K)} {ℳ : G → Submodule K M}
    {r : ℕ} {ρ : Fin r → GradedAlgRetract ℛ} {s : Fin r → G} :
    IsHilbertDecomposition ℛ ℳ ρ s ↔
      ∃ e : M ≃ₗ[K] (∀ i : Fin r, (ρ i).RetractModule),
        ∀ (g : G) (x : M), x ∈ ℳ g ↔ ∀ i : Fin r, e x i ∈ (ρ i).piece (g - s i) := Iff.rfl

/-- Along a Hilbert decomposition, `finrank K (ℳ g)` equals the sum of piece `finrank`s. -/
theorem IsHilbertDecomposition.finrank_eq_sum {K : Type u} {σ : Type v} {G : Type*} {M : Type w}
    [Field K] [AddCommGroup G] [AddCommGroup M] [Module K M]
    {ℛ : G → Submodule K (MvPolynomial σ K)} {ℳ : G → Submodule K M}
    {r : ℕ} {ρ : Fin r → GradedAlgRetract ℛ} {s : Fin r → G}
    (hH : IsHilbertDecomposition ℛ ℳ ρ s) (g : G)
    [∀ i : Fin r, Module.Finite K ((ρ i).piece (g - s i))] :
    Module.finrank K (ℳ g) = ∑ i : Fin r, Module.finrank K ((ρ i).piece (g - s i)) := by
  obtain ⟨e, he⟩ := hH
  let ePiece : ℳ g ≃ₗ[K] (∀ i : Fin r, (ρ i).piece (g - s i)) :=
    { toFun := fun x i ↦ ⟨e x.val i, (he g x.val).mp x.property i⟩
      invFun := fun y ↦ ⟨e.symm (fun i ↦ (y i).val), (he g _).mpr fun i ↦ by simp [(y i).property]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ funext fun i ↦ Subtype.ext (congrFun (e.apply_symm_apply _) i)
      map_add' := fun x₁ x₂ ↦ funext fun i ↦ Subtype.ext (congrFun (map_add e x₁.val x₂.val) i)
      map_smul' := fun c x ↦ funext fun i ↦ Subtype.ext (congrFun (map_smul e c x.val) i) }
  rw [ePiece.finrank_eq, Module.finrank_pi_fintype]

/-- Hilbert depth of `ρ : Fin r → GradedAlgRetract ℛ`, defined as the graded depth of
`∀ i : Fin r, (ρ i).RetractModule`. -/
noncomputable def decompHilbertDepth {K : Type u} {σ : Type v} {G : Type*}
    [CommRing K] [AddCommMonoid G] {ℛ : G → Submodule K (MvPolynomial σ K)}
    {r : ℕ} (ρ : Fin r → GradedAlgRetract ℛ) : ℕ∞ :=
  mvPolyGradedDepth K σ (∀ i : Fin r, (ρ i).RetractModule)

/-- Definitional unfolding of `MvPolynomial.decompHilbertDepth`. -/
lemma decompHilbertDepth_def {K : Type u} {σ : Type v} {G : Type*}
    [CommRing K] [AddCommMonoid G] {ℛ : G → Submodule K (MvPolynomial σ K)}
    {r : ℕ} (ρ : Fin r → GradedAlgRetract ℛ) :
    decompHilbertDepth ρ = mvPolyGradedDepth K σ (∀ i : Fin r, (ρ i).RetractModule) := rfl

/-- `decompHilbertDepth ρ` equals `⨅ i : Fin r, mvPolyGradedDepth K σ (ρ i).RetractModule`. -/
theorem decompHilbertDepth_eq_iInf {K : Type u} {σ : Type v} {G : Type*}
    [CommRing K] [AddCommMonoid G] {ℛ : G → Submodule K (MvPolynomial σ K)}
    {r : ℕ} (ρ : Fin r → GradedAlgRetract ℛ) :
    decompHilbertDepth ρ = ⨅ i : Fin r, mvPolyGradedDepth K σ (ρ i).RetractModule :=
  Ideal.depth_pi (coordVarIdeal K (Set.univ : Set σ)) (fun i : Fin r ↦ (ρ i).RetractModule)

@[simp, grind =] theorem decompHilbertDepth_zero {K : Type u} {σ : Type v} {G : Type*}
    [CommRing K] [AddCommMonoid G] {ℛ : G → Submodule K (MvPolynomial σ K)}
    (ρ : Fin 0 → GradedAlgRetract ℛ) : decompHilbertDepth ρ = ⊤ := by
  simp [decompHilbertDepth_eq_iInf]

@[simp, grind =] theorem decompHilbertDepth_singleton {K : Type u} {σ : Type v} {G : Type*}
    [CommRing K] [AddCommMonoid G] {ℛ : G → Submodule K (MvPolynomial σ K)}
    (ρ : Fin 1 → GradedAlgRetract ℛ) :
    decompHilbertDepth ρ = mvPolyGradedDepth K σ (ρ 0).RetractModule := by
  rw [decompHilbertDepth_eq_iInf, ciInf_unique]; rfl

/-- Standard $\mathbb{Z}$-graded Hilbert depth $\mathrm{hdepth}_1(M) \in \mathbb{N}^\infty$. -/
noncomputable def zHilbertDepth {K : Type u} (σ : Type v) {M : Type w}
    [CommRing K] [AddCommGroup M] [Module K M] (ℳ : ℤ → Submodule K M) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ (r : ℕ) (ρ : Fin r → GradedAlgRetract (zGradedPiece K σ)) (s : Fin r → ℤ),
    IsHilbertDecomposition (zGradedPiece K σ) ℳ ρ s ∧ d = decompHilbertDepth ρ}

/-- Definitional unfolding of `MvPolynomial.zHilbertDepth`. -/
lemma zHilbertDepth_def {K : Type u} (σ : Type v) {M : Type w}
    [CommRing K] [AddCommGroup M] [Module K M] (ℳ : ℤ → Submodule K M) :
    zHilbertDepth σ ℳ = sSup {d : ℕ∞ | ∃ (r : ℕ) (ρ : Fin r → GradedAlgRetract (zGradedPiece K σ))
      (s : Fin r → ℤ), IsHilbertDecomposition (zGradedPiece K σ) ℳ ρ s ∧
        d = decompHilbertDepth ρ} := rfl

/-- Multigraded Hilbert depth $\mathrm{hdepth}_n(M) \in \mathbb{N}^\infty$. -/
noncomputable def multigradedHilbertDepth {K : Type u} {σ : Type v} {M : Type w}
    [CommRing K] [AddCommGroup M] [Module K M] (ℳ : (σ →₀ ℤ) → Submodule K M) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ (r : ℕ) (ρ : Fin r → GradedAlgRetract (multigradedPiece K σ))
    (s : Fin r → (σ →₀ ℤ)),
    IsHilbertDecomposition (multigradedPiece K σ) ℳ ρ s ∧ d = decompHilbertDepth ρ}

/-- Definitional unfolding of `MvPolynomial.multigradedHilbertDepth`. -/
lemma multigradedHilbertDepth_def {K : Type u} {σ : Type v} {M : Type w}
    [CommRing K] [AddCommGroup M] [Module K M] (ℳ : (σ →₀ ℤ) → Submodule K M) :
    multigradedHilbertDepth ℳ = sSup {d : ℕ∞ | ∃ (r : ℕ)
      (ρ : Fin r → GradedAlgRetract (multigradedPiece K σ)) (s : Fin r → (σ →₀ ℤ)),
      IsHilbertDecomposition (multigradedPiece K σ) ℳ ρ s ∧ d = decompHilbertDepth ρ} := rfl

/-- Every $\mathbb{Z}$-Hilbert decomposition bounds `zHilbertDepth σ ℳ` below. -/
theorem IsHilbertDecomposition.le_zHilbertDepth {K : Type u} {σ : Type v} {M : Type w}
    [CommRing K] [AddCommGroup M] [Module K M] {ℳ : ℤ → Submodule K M}
    {r : ℕ} {ρ : Fin r → GradedAlgRetract (zGradedPiece K σ)} {s : Fin r → ℤ}
    (hH : IsHilbertDecomposition (zGradedPiece K σ) ℳ ρ s) :
    decompHilbertDepth ρ ≤ zHilbertDepth σ ℳ := le_sSup ⟨r, ρ, s, hH, rfl⟩

/-- Every multigraded Hilbert decomposition bounds `multigradedHilbertDepth ℳ` below. -/
theorem IsHilbertDecomposition.le_multigradedHilbertDepth {K : Type u} {σ : Type v} {M : Type w}
    [CommRing K] [AddCommGroup M] [Module K M] {ℳ : (σ →₀ ℤ) → Submodule K M}
    {r : ℕ} {ρ : Fin r → GradedAlgRetract (multigradedPiece K σ)} {s : Fin r → (σ →₀ ℤ)}
    (hH : IsHilbertDecomposition (multigradedPiece K σ) ℳ ρ s) :
    decompHilbertDepth ρ ≤ multigradedHilbertDepth ℳ := le_sSup ⟨r, ρ, s, hH, rfl⟩

private lemma isHilbertDecomposition_of_subsingleton {K : Type u} {σ : Type v} {G : Type*}
    {M : Type w} [CommRing K] [AddCommGroup G] [AddCommGroup M] [Module K M] [Subsingleton M]
    (ℛ : G → Submodule K (MvPolynomial σ K)) (ℳ : G → Submodule K M) :
    IsHilbertDecomposition ℛ ℳ (Fin.elim0 : Fin 0 → GradedAlgRetract ℛ) Fin.elim0 :=
  ⟨{ toFun := fun _ i ↦ i.elim0, invFun := fun _ ↦ 0,
     left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ funext fun i ↦ i.elim0,
     map_add' := fun _ _ ↦ funext fun i ↦ i.elim0, map_smul' := fun _ _ ↦ funext fun i ↦ i.elim0 },
   fun g x ↦ ⟨fun _ i ↦ i.elim0, fun _ ↦ Subsingleton.elim x 0 ▸ (ℳ g).zero_mem⟩⟩

@[simp, grind =] theorem zHilbertDepth_of_subsingleton {K : Type u} (σ : Type v) {M : Type w}
    [CommRing K] [AddCommGroup M] [Module K M] [Subsingleton M] (ℳ : ℤ → Submodule K M) :
    zHilbertDepth σ ℳ = ⊤ :=
  eq_top_iff.mpr <| (decompHilbertDepth_zero _).symm.trans_le
    (isHilbertDecomposition_of_subsingleton (zGradedPiece K σ) ℳ).le_zHilbertDepth

@[simp, grind =] theorem multigradedHilbertDepth_of_subsingleton {K : Type u} {σ : Type v}
    {M : Type w} [CommRing K] [AddCommGroup M] [Module K M] [Subsingleton M]
    (ℳ : (σ →₀ ℤ) → Submodule K M) : multigradedHilbertDepth ℳ = ⊤ :=
  eq_top_iff.mpr <| (decompHilbertDepth_zero _).symm.trans_le
    (isHilbertDecomposition_of_subsingleton (multigradedPiece K σ) ℳ).le_multigradedHilbertDepth

private lemma isHilbertDecomposition_congr {K : Type u} {σ : Type v} {G : Type*}
    {M : Type w} {N : Type*} [CommRing K] [AddCommGroup G] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {ℛ : G → Submodule K (MvPolynomial σ K)}
    {ℳ : G → Submodule K M} {𝒩 : G → Submodule K N} (f : M ≃ₗ[K] N)
    (hf : ∀ g x, x ∈ ℳ g ↔ f x ∈ 𝒩 g) {r : ℕ} {ρ : Fin r → GradedAlgRetract ℛ} {s : Fin r → G}
    (hH : IsHilbertDecomposition ℛ ℳ ρ s) : IsHilbertDecomposition ℛ 𝒩 ρ s := by
  obtain ⟨e, he⟩ := hH
  refine ⟨f.symm.trans e, fun g y ↦ ?_⟩
  have hy := hf g (f.symm y); rw [f.apply_symm_apply] at hy
  exact hy.symm.trans (he g (f.symm y))

/-- `zHilbertDepth` is invariant under degree-preserving `K`-linear equivalences. -/
theorem zHilbertDepth_congr_linearEquiv {K : Type u} (σ : Type v) {M : Type w} {N : Type*}
    [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {ℳ : ℤ → Submodule K M} {𝒩 : ℤ → Submodule K N} (e : M ≃ₗ[K] N)
    (he : ∀ d x, x ∈ ℳ d ↔ e x ∈ 𝒩 d) : zHilbertDepth σ ℳ = zHilbertDepth σ 𝒩 := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨_, _, _, hH, rfl⟩; exact (isHilbertDecomposition_congr e he hH).le_zHilbertDepth
  · rintro _ ⟨_, _, _, hH, rfl⟩
    refine (isHilbertDecomposition_congr e.symm (fun d y ↦ ?_) hH).le_zHilbertDepth
    have hy := (he d (e.symm y)).symm; rwa [e.apply_symm_apply] at hy

/-- `zHilbertDepth` is invariant under degree-preserving `MvPolynomial σ K`-linear equivalences. -/
theorem zHilbertDepth_congr {K : Type u} (σ : Type v) {M : Type w} {N : Type*}
    [CommRing K] [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [AddCommGroup N] [Module K N]
    [Module (MvPolynomial σ K) N] [IsScalarTower K (MvPolynomial σ K) N]
    {ℳ : ℤ → Submodule K M} {𝒩 : ℤ → Submodule K N} (e : M ≃ₗ[MvPolynomial σ K] N)
    (he : ∀ d x, x ∈ ℳ d ↔ e x ∈ 𝒩 d) : zHilbertDepth σ ℳ = zHilbertDepth σ 𝒩 :=
  zHilbertDepth_congr_linearEquiv σ (e.restrictScalars K) he

/-- `multigradedHilbertDepth` is invariant under degree-preserving `K`-linear equivalences. -/
theorem multigradedHilbertDepth_congr_linearEquiv {K : Type u} {σ : Type v} {M : Type w}
    {N : Type*} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {ℳ : (σ →₀ ℤ) → Submodule K M} {𝒩 : (σ →₀ ℤ) → Submodule K N} (e : M ≃ₗ[K] N)
    (he : ∀ a x, x ∈ ℳ a ↔ e x ∈ 𝒩 a) :
    multigradedHilbertDepth ℳ = multigradedHilbertDepth 𝒩 := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨_, _, _, hH, rfl⟩
    exact (isHilbertDecomposition_congr e he hH).le_multigradedHilbertDepth
  · rintro _ ⟨_, _, _, hH, rfl⟩
    refine (isHilbertDecomposition_congr e.symm (fun a y ↦ ?_) hH).le_multigradedHilbertDepth
    have hy := (he a (e.symm y)).symm; rwa [e.apply_symm_apply] at hy

/-- `multigradedHilbertDepth` is invariant under degree-preserving `MvPolynomial σ K`-linear
equivalences. -/
theorem multigradedHilbertDepth_congr {K : Type u} {σ : Type v} {M : Type w} {N : Type*}
    [CommRing K] [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [AddCommGroup N] [Module K N]
    [Module (MvPolynomial σ K) N] [IsScalarTower K (MvPolynomial σ K) N]
    {ℳ : (σ →₀ ℤ) → Submodule K M} {𝒩 : (σ →₀ ℤ) → Submodule K N} (e : M ≃ₗ[MvPolynomial σ K] N)
    (he : ∀ a x, x ∈ ℳ a ↔ e x ∈ 𝒩 a) :
    multigradedHilbertDepth ℳ = multigradedHilbertDepth 𝒩 :=
  multigradedHilbertDepth_congr_linearEquiv (e.restrictScalars K) he

@[simp, grind =] theorem zHilbertDepth_shiftZGradedPiece {K : Type u} (σ : Type v) {M : Type w}
    [CommRing K] [AddCommGroup M] [Module K M] (ℳ : ℤ → Submodule K M) (d₀ : ℤ) :
    zHilbertDepth σ (shiftZGradedPiece ℳ d₀) = zHilbertDepth σ ℳ := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨_, ρ, s, ⟨e, he⟩, rfl⟩
    refine IsHilbertDecomposition.le_zHilbertDepth (s := fun i ↦ s i - d₀) ⟨e, fun d x ↦ ?_⟩
    have hd := he (d + d₀) x
    rw [shiftZGradedPiece_apply, add_sub_cancel_right] at hd
    exact hd.trans (forall_congr' fun i ↦ by rw [sub_sub_eq_add_sub, add_sub_assoc])
  · rintro _ ⟨_, ρ, s, ⟨e, he⟩, rfl⟩
    refine IsHilbertDecomposition.le_zHilbertDepth (s := fun i ↦ s i + d₀) ⟨e, fun d x ↦ ?_⟩
    have hd := he (d - d₀) x
    rw [← mem_shiftZGradedPiece_iff] at hd
    exact hd.trans (forall_congr' fun i ↦ by rw [sub_add_eq_sub_sub_swap])

@[simp, grind =] theorem multigradedHilbertDepth_shiftMultigradedPiece {K : Type u} {σ : Type v}
    {M : Type w} [CommRing K] [AddCommGroup M] [Module K M] (ℳ : (σ →₀ ℤ) → Submodule K M)
    (a₀ : σ →₀ ℤ) :
    multigradedHilbertDepth (shiftMultigradedPiece ℳ a₀) = multigradedHilbertDepth ℳ := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨_, ρ, s, ⟨e, he⟩, rfl⟩
    refine IsHilbertDecomposition.le_multigradedHilbertDepth (s := fun i ↦ s i - a₀)
      ⟨e, fun a x ↦ ?_⟩
    have ha := he (a + a₀) x
    rw [shiftMultigradedPiece_apply, add_sub_cancel_right] at ha
    exact ha.trans (forall_congr' fun i ↦ by rw [sub_sub_eq_add_sub, add_sub_assoc])
  · rintro _ ⟨_, ρ, s, ⟨e, he⟩, rfl⟩
    refine IsHilbertDecomposition.le_multigradedHilbertDepth (s := fun i ↦ s i + a₀)
      ⟨e, fun a x ↦ ?_⟩
    have ha := he (a - a₀) x
    rw [← mem_shiftMultigradedPiece_iff] at ha
    exact ha.trans (forall_congr' fun i ↦ by rw [sub_add_eq_sub_sub_swap])

/-- On any nontrivial $\mathbb{Z}$-graded module over `[Field K] [Fintype σ]`,
`zHilbertDepth σ ℳ ≤ Fintype.card σ`. -/
theorem zHilbertDepth_le_card {K : Type u} (σ : Type v) {M : Type w}
    [Field K] [Fintype σ] [AddCommGroup M] [Module K M] [Nontrivial M] (ℳ : ℤ → Submodule K M) :
    zHilbertDepth σ ℳ ≤ (Fintype.card σ : ℕ∞) := by
  refine sSup_le ?_; rintro _ ⟨r, ρ, _, ⟨e, _⟩, rfl⟩
  cases r with
  | zero =>
    exfalso; obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact hx (e.injective (funext fun i ↦ i.elim0))
  | succ _ =>
    rw [decompHilbertDepth_eq_iInf]
    exact (iInf_le _ 0).trans ((ρ 0).mvPolyGradedDepth_retractModule_zGradedPiece.trans_le
      (Nat.cast_le.mpr (ρ 0).zRank_le_card))

end HilbertDepth

/-! ### 2. Retract-based Stanley depth (`zStanleyDepth`) and fundamental inequalities -/

section RetractStanleyAndInequalities
universe u v w
variable {K : Type u} {σ : Type v} {M : Type w} [CommRing K]
  [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
  [IsScalarTower K (MvPolynomial σ K) M]

/-- Evaluation `K`-linear map `ρ.RetractModule →ₗ[K] M` sending `y ↦ (y.val : S) • u`. -/
noncomputable def retractStanleyEval {G : Type*} [AddCommMonoid G]
    {ℛ : G → Submodule K (MvPolynomial σ K)} (ρ : GradedAlgRetract ℛ) (u : M) :
    ρ.RetractModule →ₗ[K] M where
  toFun y := (y.val : MvPolynomial σ K) • u
  map_add' x y := add_smul (x.val : MvPolynomial σ K) (y.val : MvPolynomial σ K) u
  map_smul' c y := by
    rw [RingHom.id_apply, ρ.val_smul_base, Subalgebra.coe_smul, smul_assoc]

@[simp, grind =] theorem retractStanleyEval_apply {G : Type*} [AddCommMonoid G]
    {ℛ : G → Submodule K (MvPolynomial σ K)} (ρ : GradedAlgRetract ℛ) (u : M)
    (y : ρ.RetractModule) : retractStanleyEval ρ u y = (y.val : MvPolynomial σ K) • u := rfl

/-- `K`-subspace `R_ρ · u ⊆ M` spanned by the action of `ρ.subalgebra` on `u`. -/
noncomputable def retractStanleySubspace {G : Type*} [AddCommMonoid G]
    {ℛ : G → Submodule K (MvPolynomial σ K)} (ρ : GradedAlgRetract ℛ) (u : M) : Submodule K M :=
  LinearMap.range (retractStanleyEval ρ u)

/-- General $G$-graded retract Stanley generator predicate. -/
def IsRetractStanleyGenerator {G : Type*} [AddCommMonoid G]
    (ℛ : G → Submodule K (MvPolynomial σ K)) (ℳ : G → Submodule K M)
    (ρ : GradedAlgRetract ℛ) (u : M) : Prop :=
  (∃ g : G, u ∈ ℳ g) ∧ Function.Injective (retractStanleyEval ρ u)

/-- General $G$-graded retract Stanley decomposition predicate. -/
def IsRetractStanleyDecomposition {G : Type*} [AddCommMonoid G]
    (ℛ : G → Submodule K (MvPolynomial σ K)) (ℳ : G → Submodule K M)
    {r : ℕ} (ρ : Fin r → GradedAlgRetract ℛ) (u : Fin r → M) : Prop :=
  (∀ i : Fin r, IsRetractStanleyGenerator ℛ ℳ (ρ i) (u i)) ∧
    DirectSum.IsInternal fun i : Fin r ↦ retractStanleySubspace (ρ i) (u i)

/-- General $G$-graded retract Stanley depth. -/
noncomputable def retractStanleyDepth {G : Type*} [AddCommMonoid G]
    (ℛ : G → Submodule K (MvPolynomial σ K)) (ℳ : G → Submodule K M) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ (r : ℕ) (ρ : Fin r → GradedAlgRetract ℛ) (u : Fin r → M),
    IsRetractStanleyDecomposition ℛ ℳ ρ u ∧ d = decompHilbertDepth ρ}

/-- Standard $\mathbb{Z}$-graded Stanley generator `(ρ, u)` in `(M, ℳ)`. -/
def IsZStanleyGenerator (ℳ : ℤ → Submodule K M)
    (ρ : GradedAlgRetract (zGradedPiece K σ)) (u : M) : Prop :=
  IsRetractStanleyGenerator (zGradedPiece K σ) ℳ ρ u

@[simp, grind =] theorem isZStanleyGenerator_iff {ℳ : ℤ → Submodule K M}
    {ρ : GradedAlgRetract (zGradedPiece K σ)} {u : M} :
    IsZStanleyGenerator ℳ ρ u ↔
      (∃ d : ℤ, u ∈ ℳ d) ∧ Function.Injective (retractStanleyEval ρ u) := Iff.rfl

/-- Standard $\mathbb{Z}$-graded Stanley decomposition `(ρ, u)` of `(M, ℳ)`. -/
def IsZStanleyDecomposition (ℳ : ℤ → Submodule K M)
    {r : ℕ} (ρ : Fin r → GradedAlgRetract (zGradedPiece K σ)) (u : Fin r → M) : Prop :=
  IsRetractStanleyDecomposition (zGradedPiece K σ) ℳ ρ u

@[simp, grind =] theorem isZStanleyDecomposition_iff {ℳ : ℤ → Submodule K M}
    {r : ℕ} {ρ : Fin r → GradedAlgRetract (zGradedPiece K σ)} {u : Fin r → M} :
    IsZStanleyDecomposition ℳ ρ u ↔
      (∀ i : Fin r, IsZStanleyGenerator ℳ (ρ i) (u i)) ∧
        DirectSum.IsInternal fun i : Fin r ↦ retractStanleySubspace (ρ i) (u i) := Iff.rfl

variable (σ) in
/-- Standard $\mathbb{Z}$-graded Stanley depth $\mathrm{sdepth}_1(M) \in \mathbb{N}^\infty$. -/
noncomputable def zStanleyDepth (ℳ : ℤ → Submodule K M) : ℕ∞ :=
  retractStanleyDepth (zGradedPiece K σ) ℳ

/-- Definitional unfolding of `MvPolynomial.zStanleyDepth`. -/
lemma zStanleyDepth_def (ℳ : ℤ → Submodule K M) :
    zStanleyDepth σ ℳ = sSup {d : ℕ∞ | ∃ (r : ℕ) (ρ : Fin r → GradedAlgRetract (zGradedPiece K σ))
      (u : Fin r → M), IsZStanleyDecomposition ℳ ρ u ∧ d = decompHilbertDepth ρ} := rfl

/-- Retract-based multigraded Stanley depth $\mathrm{sdepth}_n(M) \in \mathbb{N}^\infty$. -/
noncomputable def multigradedRetractStanleyDepth (ℳ : (σ →₀ ℤ) → Submodule K M) : ℕ∞ :=
  retractStanleyDepth (multigradedPiece K σ) ℳ

private lemma isHilbertDecomposition_of_isRetractStanleyDecomposition {G : Type*}
    [AddCommGroup G] [DecidableEq G] {ℛ : G → Submodule K (MvPolynomial σ K)}
    [DirectSum.Decomposition ℛ] {ℳ : G → Submodule K M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul ℛ ℳ] {r : ℕ} {ρ : Fin r → GradedAlgRetract ℛ} {u : Fin r → M}
    (hD : IsRetractStanleyDecomposition ℛ ℳ ρ u) :
    ∃ s : Fin r → G, IsHilbertDecomposition ℛ ℳ ρ s := by
  classical
  choose s hs using fun i : Fin r ↦ (hD.1 i).1
  let Ψ : (∀ i : Fin r, (ρ i).RetractModule) →ₗ[K] M :=
    ∑ i : Fin r, (retractStanleyEval (ρ i) (u i)).comp (LinearMap.proj i)
  have hΨ_apply (y : ∀ i : Fin r, (ρ i).RetractModule) :
      Ψ y = ∑ i : Fin r, retractStanleyEval (ρ i) (u i) (y i) := by simp [Ψ]
  have hbij : Function.Bijective Ψ := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro y hy
      rw [LinearMap.mem_ker, hΨ_apply] at hy
      have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
        hD.2.submodule_iSupIndep Finset.univ
        (fun i ↦ retractStanleyEval (ρ i) (u i) (y i)) (fun i _ ↦ ⟨y i, rfl⟩) hy
      exact funext fun i ↦ (hD.1 i).2
        ((hind i (Finset.mem_univ i)).trans (map_zero (retractStanleyEval (ρ i) (u i))).symm)
    · have hx : x ∈ ⨆ i : Fin r, retractStanleySubspace (ρ i) (u i) :=
        hD.2.submodule_iSup_eq_top ▸ Submodule.mem_top
      obtain ⟨w, hw, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).mp hx
      choose y hy using fun i : Fin r ↦ hw i
      refine ⟨y, ?_⟩; rw [hΨ_apply]
      exact (Finset.sum_congr rfl fun i _ ↦ hy i).trans
        (Finsupp.sum_fintype w (fun _ z ↦ z) fun _ ↦ rfl).symm
  let e : M ≃ₗ[K] (∀ i : Fin r, (ρ i).RetractModule) := (LinearEquiv.ofBijective Ψ hbij).symm
  refine ⟨s, e, fun g x ↦ ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩⟩
  · let y := e x
    have hΨy : Ψ y = x := e.symm_apply_apply x
    let y' : ∀ i : Fin r, (ρ i).RetractModule := fun i ↦
      (DirectSum.decompose (ρ i).piece (y i) (g - s i) : (ρ i).RetractModule)
    let proj_g : M →ₗ[K] M :=
      { toFun := fun z ↦ (DirectSum.decompose ℳ z g : M)
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun c z ↦ by
          change ((DirectSum.decomposeLinearEquiv ℳ (c • z)) g : M) = _
          rw [map_smul]; rfl }
    have hΨy' : Ψ y' = x := by
      have hterm (i : Fin r) : retractStanleyEval (ρ i) (u i) (y' i) =
          proj_g (((y i).val : MvPolynomial σ K) • u i) := by
        have hval : ((y' i).val : MvPolynomial σ K) =
            (DirectSum.decompose ℛ ((y i).val : MvPolynomial σ K) (g - s i) : MvPolynomial σ K) :=
          TauCeti.DirectSum.map_decompose_restrict ℛ (ρ i).piece (ρ i).valLinearMap
            (fun _ _ h ↦ (ρ i).mem_piece_iff.mp h) (g - s i) (y i)
        have hsmul := DirectSum.coe_decompose_smul_add_of_right_mem ℛ ℳ
          (a := ((y i).val : MvPolynomial σ K)) (i := g - s i) (hs i)
        rw [sub_add_cancel] at hsmul
        exact (congrArg (· • u i) hval).trans hsmul.symm
      rw [hΨ_apply]
      calc ∑ i : Fin r, retractStanleyEval (ρ i) (u i) (y' i)
          = ∑ i : Fin r, proj_g (((y i).val : MvPolynomial σ K) • u i) :=
              Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = proj_g (Ψ y) := by rw [hΨ_apply]; exact (map_sum proj_g _ _).symm
        _ = x := by rw [hΨy]; exact DirectSum.decompose_of_mem_same ℳ hx
    have heq : y' = y := hbij.1 (hΨy'.trans hΨy.symm)
    intro i; change y i ∈ (ρ i).piece (g - s i)
    rw [← heq]; exact (DirectSum.decompose (ρ i).piece (y i) (g - s i)).property
  · have hΨ : ∑ i : Fin r, ((e x i).val : MvPolynomial σ K) • u i = x := by
      change ∑ i : Fin r, retractStanleyEval (ρ i) (u i) (e x i) = x
      rw [← hΨ_apply]; exact e.symm_apply_apply x
    rw [← hΨ]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hmem : ((e x i).val : MvPolynomial σ K) • u i ∈ ℳ ((g - s i) +ᵥ s i) :=
      SetLike.GradedSMul.smul_mem ((ρ i).mem_piece_iff.mp (hy i)) (hs i)
    rwa [vadd_eq_add, sub_add_cancel] at hmem

/-- Fundamental inequality $\mathrm{sdepth}_1(M) \le \mathrm{hdepth}_1(M)$ for every
$\mathbb{Z}$-graded `MvPolynomial σ K`-module `(M, ℳ)`. -/
theorem zStanleyDepth_le_zHilbertDepth (ℳ : ℤ → Submodule K M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (zGradedPiece K σ) ℳ] :
    zStanleyDepth σ ℳ ≤ zHilbertDepth σ ℳ := by
  refine sSup_le ?_; rintro _ ⟨_, _, _, hD, rfl⟩
  obtain ⟨_, hH⟩ := isHilbertDecomposition_of_isRetractStanleyDecomposition hD
  exact hH.le_zHilbertDepth

private lemma coordRetract_stanleyEval_bridge (m : M) (Z : Finset σ) :
    let ρ := coordGradedAlgRetract K (multigradedPiece K σ) monomial_coeff_mem_multigradedPiece Z
    (Function.Injective (retractStanleyEval ρ m) ↔ Function.Injective (stanleyEval K m Z)) ∧
      retractStanleySubspace ρ m = stanleySubspace K m Z := by
  classical
  intro ρ
  let ι : MvPolynomial ↥Z K →ₐ[K] MvPolynomial σ K := rename Subtype.val
  let π : MvPolynomial σ K →ₐ[K] MvPolynomial ↥Z K :=
    aeval fun i : σ ↦ if hi : i ∈ Z then X ⟨i, hi⟩ else 0
  have hπι : π.comp ι = AlgHom.id K _ := algHom_ext fun ⟨i, hi⟩ ↦ by simp [ι, π, hi]
  have hιπ : ι.comp π = ρ.endomorphism := algHom_ext fun i ↦ by
    by_cases hi : i ∈ Z
    · simp [ι, π, ρ, hi, coordGradedAlgRetract_X_of_mem _ hi]
    · simp [ι, π, ρ, hi, coordGradedAlgRetract_X_of_notMem _ hi]
  let eZ : MvPolynomial ↥Z K ≃ₗ[K] ρ.RetractModule :=
    { toFun := fun f ↦ ⟨⟨ι f, GradedAlgRetract.mem_subalgebra_iff.mpr <| by
        rw [← hιπ, AlgHom.comp_apply, show π (ι f) = f from AlgHom.congr_fun hπι f]⟩⟩
      invFun := fun y ↦ π (y.val : MvPolynomial σ K)
      left_inv := fun f ↦ AlgHom.congr_fun hπι f
      right_inv := fun y ↦ GradedAlgRetract.RetractModule.ext <| Subtype.ext <| by
        change (ι.comp π) (y.val : MvPolynomial σ K) = y.val
        rw [hιπ]; exact ρ.endomorphism_coe_subalgebra y.val
      map_add' := fun f g ↦ GradedAlgRetract.RetractModule.ext <| Subtype.ext (map_add ι f g)
      map_smul' := fun c f ↦ GradedAlgRetract.RetractModule.ext <| Subtype.ext (map_smul ι c f) }
  have hcomp : retractStanleyEval ρ m ∘ₗ eZ.toLinearMap = stanleyEval K m Z :=
    LinearMap.ext fun f ↦ by
      change ((ι f : MvPolynomial σ K) • m) = stanleyEval K m Z f
      simp [ι, stanleyEval_apply]
  refine ⟨⟨fun hinj ↦ hcomp ▸ hinj.comp eZ.injective, fun hinj ↦ ?_⟩, ?_⟩
  · have h' : Function.Injective ((retractStanleyEval ρ m).comp eZ.toLinearMap) := hcomp.symm ▸ hinj
    exact Function.Injective.of_comp_right h' eZ.surjective
  · rw [stanleySubspace_def, ← hcomp, retractStanleySubspace,
      LinearMap.range_comp_of_range_eq_top _ eZ.range]

/-- Over `[Field F] [Finite σ]`, retract-based multigraded Stanley depth coincides with
`MvPolynomial.stanleyDepth`. -/
theorem multigradedRetractStanleyDepth_eq_stanleyDepth {F : Type u} {N : Type w} [Field F]
    [Finite σ] [AddCommGroup N] [Module F N] [Module (MvPolynomial σ F) N]
    [IsScalarTower F (MvPolynomial σ F) N] (ℳ : (σ →₀ ℤ) → Submodule F N) :
    multigradedRetractStanleyDepth ℳ = stanleyDepth ℳ := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨r, ρ, u, hD, rfl⟩
    let Z : Fin r → Finset σ := fun i ↦ (ρ i).supportVars
    have hρ (i : Fin r) : ρ i = coordGradedAlgRetract F (multigradedPiece F σ)
        monomial_coeff_mem_multigradedPiece (Z i) := (ρ i).eq_coordGradedAlgRetract_supportVars
    have hSD : IsStanleyDecomposition ℳ u Z := by
      refine ⟨fun i ↦ ⟨(hD.1 i).1, ?_⟩, ?_⟩
      · have hinj := (hD.1 i).2; rw [hρ i] at hinj
        exact (coordRetract_stanleyEval_bridge (u i) (Z i)).1.mp hinj
      · convert hD.2 using 1; funext i; conv_rhs => rw [hρ i]
        exact ((coordRetract_stanleyEval_bridge (u i) (Z i)).2).symm
    have hdepth : decompHilbertDepth ρ = decompStanleyDepth Z := by
      rw [decompHilbertDepth_eq_iInf, decompStanleyDepth_def]
      exact iInf_congr fun i ↦ (ρ i).mvPolyGradedDepth_retractModule_multigradedPiece_supportVars
    exact hdepth ▸ decompStanleyDepth_le_stanleyDepth hSD
  · rintro _ ⟨r, m, Z, hSD, rfl⟩
    let ρ : Fin r → GradedAlgRetract (multigradedPiece F σ) := fun i ↦
      coordGradedAlgRetract F (multigradedPiece F σ) monomial_coeff_mem_multigradedPiece (Z i)
    have hRD : IsRetractStanleyDecomposition (multigradedPiece F σ) ℳ ρ m := by
      refine ⟨fun i ↦
        ⟨(hSD.1 i).1, (coordRetract_stanleyEval_bridge (m i) (Z i)).1.mpr (hSD.1 i).2⟩, ?_⟩
      convert hSD.2 using 1; funext i; exact (coordRetract_stanleyEval_bridge (m i) (Z i)).2
    have hdepth : decompStanleyDepth Z = decompHilbertDepth ρ := by
      rw [decompHilbertDepth_eq_iInf, decompStanleyDepth_def]
      exact (iInf_congr fun i ↦ mvPolyGradedDepth_coordGradedAlgRetract _ (Z i)).symm
    exact hdepth ▸ le_sSup ⟨r, ρ, m, hRD, rfl⟩

/-- Fundamental inequality $\mathrm{sdepth}_n(N) \le \mathrm{hdepth}_n(N)$ for every
$\mathbb{Z}^\sigma$-graded `MvPolynomial σ F`-module `(N, ℳ)` over a field `F`. -/
theorem stanleyDepth_le_multigradedHilbertDepth {F : Type u} {N : Type w} [Field F]
    [DecidableEq (σ →₀ ℤ)] [AddCommGroup N] [Module F N] [Module (MvPolynomial σ F) N]
    [IsScalarTower F (MvPolynomial σ F) N] (ℳ : (σ →₀ ℤ) → Submodule F N)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (multigradedPiece F σ) ℳ] :
    stanleyDepth ℳ ≤ multigradedHilbertDepth ℳ := by
  refine sSup_le ?_; rintro _ ⟨r, m, Z, hSD, rfl⟩
  let ρ : Fin r → GradedAlgRetract (multigradedPiece F σ) := fun i ↦
    coordGradedAlgRetract F (multigradedPiece F σ) monomial_coeff_mem_multigradedPiece (Z i)
  have hRD : IsRetractStanleyDecomposition (multigradedPiece F σ) ℳ ρ m := by
    refine ⟨fun i ↦ ⟨(hSD.1 i).1, (coordRetract_stanleyEval_bridge (m i) (Z i)).1.mpr (hSD.1 i).2⟩,
      ?_⟩
    convert hSD.2 using 1; funext i; exact (coordRetract_stanleyEval_bridge (m i) (Z i)).2
  obtain ⟨_, hH⟩ := isHilbertDecomposition_of_isRetractStanleyDecomposition hRD
  have hdepth : decompStanleyDepth Z = decompHilbertDepth ρ := by
    rw [decompHilbertDepth_eq_iInf, decompStanleyDepth_def]
    exact (iInf_congr fun i ↦ mvPolyGradedDepth_coordGradedAlgRetract _ (Z i)).symm
  exact hdepth ▸ hH.le_multigradedHilbertDepth

omit [Module (MvPolynomial σ K) M] [IsScalarTower K (MvPolynomial σ K) M] in
/-- Coarsening inequality $\mathrm{hdepth}_n(M) \le \mathrm{hdepth}_1(M)$ for every
$\mathbb{Z}^\sigma$-graded vector space `(M, ℳ)` with `[DirectSum.Decomposition ℳ]`. -/
theorem multigradedHilbertDepth_le_zHilbertDepth_coarsen [DecidableEq (σ →₀ ℤ)]
    (ℳ : (σ →₀ ℤ) → Submodule K M) [DirectSum.Decomposition ℳ] :
    multigradedHilbertDepth ℳ ≤ zHilbertDepth σ (TauCeti.coarsenGrading ℳ totalIntDegree) := by
  classical
  refine sSup_le ?_; rintro _ ⟨r, ρ, s, ⟨e, he⟩, rfl⟩
  let ρ' : Fin r → GradedAlgRetract (zGradedPiece K σ) := fun i ↦ (ρ i).coarsen
  let s' : Fin r → ℤ := fun i ↦ totalIntDegree (s i)
  let emod (i : Fin r) : (ρ i).RetractModule ≃ₗ[MvPolynomial σ K] (ρ' i).RetractModule :=
    { toFun := fun y ↦ ⟨y.val⟩, invFun := fun y ↦ ⟨y.val⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ GradedAlgRetract.RetractModule.ext <|
        Subtype.ext rfl }
  let e' : M ≃ₗ[K] (∀ i : Fin r, (ρ' i).RetractModule) :=
    e.trans (LinearEquiv.piCongrRight fun i ↦ (emod i).restrictScalars K)
  have hdepth : decompHilbertDepth ρ = decompHilbertDepth ρ' := by
    rw [decompHilbertDepth_eq_iInf, decompHilbertDepth_eq_iInf]
    exact iInf_congr fun i ↦ mvPolyGradedDepth_congr (emod i)
  refine hdepth ▸ IsHilbertDecomposition.le_zHilbertDepth (ρ := ρ') (s := s') ⟨e', fun d x ↦ ?_⟩
  refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
  · refine TauCeti.coarsenGrading_induction hx (fun a ha z hz ↦ ?_) (by simp)
      (fun z₁ z₂ hz₁ hz₂ ↦ by rw [map_add, Pi.add_apply]; exact Submodule.add_mem _ hz₁ hz₂)
    have hmem : ((e z i).val : MvPolynomial σ K) ∈ multigradedPiece K σ (a - s i) :=
      ((ρ i).mem_piece_iff).mp ((he a z).mp hz i)
    have hdeg : totalIntDegree (a - s i) = d - s' i := by rw [map_sub, ha]
    change ((e z i).val : MvPolynomial σ K) ∈ zGradedPiece K σ (d - s' i)
    rw [← coarsenMultigradedPiece_multigradedPiece K σ, ← hdeg]
    exact TauCeti.mem_coarsenGrading_of_mem totalIntDegree hmem
  · rw [← DirectSum.sum_support_decompose ℳ x]
    refine Submodule.sum_mem _ fun a ha_s ↦ ?_
    by_cases had : totalIntDegree a = d
    · rw [← had]
      exact TauCeti.mem_coarsenGrading_of_mem totalIntDegree (DirectSum.decompose ℳ x a).property
    · have h0 : (DirectSum.decompose ℳ x a : M) = 0 := e.injective <| funext fun i ↦ by
        have hxi : ((e x i).val : MvPolynomial σ K) ∈ zGradedPiece K σ (d - s' i) :=
          ((ρ' i).mem_piece_iff).mp (hx i)
        let proj_i : M →ₗ[K] (ρ i).RetractModule := (LinearMap.proj i).comp e.toLinearMap
        have hcomp_sum : e x i = ∑ b ∈ (DirectSum.decompose ℳ x).support,
            e (DirectSum.decompose ℳ x b : M) i := by
          conv_lhs => rw [← DirectSum.sum_support_decompose ℳ x]
          exact map_sum proj_i _ _
        have hpiece (b : σ →₀ ℤ) :
            e (DirectSum.decompose ℳ x b : M) i ∈ (ρ i).piece (b - s i) :=
          (he b _).mp (DirectSum.decompose ℳ x b).property i
        have hval_eq : ((e (DirectSum.decompose ℳ x a : M) i).val : MvPolynomial σ K) =
            (DirectSum.decompose (multigradedPiece K σ)
              ((e x i).val : MvPolynomial σ K) (a - s i) : MvPolynomial σ K) := by
          have hrest := TauCeti.DirectSum.map_decompose_restrict (multigradedPiece K σ)
            (ρ i).piece (ρ i).valLinearMap (fun _ _ h ↦ (ρ i).mem_piece_iff.mp h) (a - s i)
            (e x i)
          simp only [GradedAlgRetract.valLinearMap_apply] at hrest
          rw [← hrest]
          refine congrArg (fun z : (ρ i).RetractModule ↦ (z.val : MvPolynomial σ K)) ?_
          conv_rhs => rw [hcomp_sum, DirectSum.decompose_sum, DirectSum.sum_apply]
          rw [Submodule.coe_sum, Finset.sum_eq_single a
            (fun b _ hba ↦ DirectSum.decompose_of_mem_ne (ρ i).piece (hpiece b)
              (fun heq ↦ hba (sub_left_injective heq)))
            (fun hnot ↦ absurd ha_s hnot),
            DirectSum.decompose_of_mem_same (ρ i).piece (hpiece a)]
        apply GradedAlgRetract.RetractModule.ext; apply Subtype.ext
        rw [map_zero]
        change ((e (DirectSum.decompose ℳ x a : M) i).val : MvPolynomial σ K) = 0
        rw [hval_eq, decompose_multigradedPiece_apply]; ext α
        rw [coeff_weightedHomogeneousComponent, weight_multigradeWeight,
          AddMonoidAlgebra.coeff_zero, _root_.zero_apply]
        split_ifs with hα
        · by_contra hc
          have hd_eq := mem_zGradedPiece_iff.mp hxi hc
          rw [← totalIntDegree_natToIntMultigrade, hα, map_sub] at hd_eq
          exact had (sub_left_injective hd_eq)
        · rfl
      rw [h0]; exact Submodule.zero_mem _

end RetractStanleyAndInequalities

/-! ### 3. Exact evaluations and concrete $\mathbb{Q}[X_0, X_1]$ witnesses -/

section EvaluationsAndWitnesses
universe u v

/-- Over `[Field K] [Fintype σ]`, `MvPolynomial σ K` has `zHilbertDepth` equal to `Fintype.card σ`.
-/
@[simp, grind =] theorem zHilbertDepth_self {K : Type u} (σ : Type v) [Field K] [Fintype σ] :
    zHilbertDepth σ (zGradedPiece K σ) = (Fintype.card σ : ℕ∞) := by
  classical
  refine le_antisymm (zHilbertDepth_le_card σ (zGradedPiece K σ)) ?_
  rw [← coarsenMultigradedPiece_multigradedPiece K σ]
  exact (stanleyDepth_self (K := K) (σ := σ)).symm.trans_le
    ((stanleyDepth_le_multigradedHilbertDepth (multigradedPiece K σ)).trans
      (multigradedHilbertDepth_le_zHilbertDepth_coarsen (multigradedPiece K σ)))

/-- Over `[Field K] [Fintype σ]`, `MvPolynomial σ K` has `multigradedHilbertDepth` equal to
`Fintype.card σ`. -/
@[simp, grind =] theorem multigradedHilbertDepth_self {K : Type u} (σ : Type v) [Field K]
    [Fintype σ] : multigradedHilbertDepth (multigradedPiece K σ) = (Fintype.card σ : ℕ∞) := by
  classical
  refine le_antisymm ?_
    ((stanleyDepth_self (K := K) (σ := σ)).symm.trans_le
      (stanleyDepth_le_multigradedHilbertDepth (multigradedPiece K σ)))
  exact (multigradedHilbertDepth_le_zHilbertDepth_coarsen (multigradedPiece K σ)).trans
    (by rw [coarsenMultigradedPiece_multigradedPiece, zHilbertDepth_self])

/-- Over `[Field K] [Finite σ]`, `MvPolynomial σ K ⧸ coordVarIdeal K Set.univ` has `zHilbertDepth`
equal to `0`. -/
@[simp, grind =] theorem zHilbertDepth_quotient_coordVarIdeal_univ {K : Type u} (σ : Type v)
    [Field K] [Finite σ] :
    zHilbertDepth σ (quotientZGradedPiece (zGradedPiece K σ)
      (coordVarIdeal K (Set.univ : Set σ))) = 0 := by
  let 𝔪 : Ideal (MvPolynomial σ K) := coordVarIdeal K (Set.univ : Set σ)
  let 𝒬 := quotientZGradedPiece (zGradedPiece K σ) 𝔪
  have h𝒬1 : 𝒬 1 = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨p, hp, rfl⟩
    rw [Submodule.mem_bot]
    change (Submodule.Quotient.mk p : MvPolynomial σ K ⧸ 𝔪) = 0
    rw [Submodule.Quotient.mk_eq_zero, mem_coordVarIdeal_univ_iff_coeff_zero]
    by_contra hc; have := mem_zGradedPiece_iff.mp hp hc; simp at this
  have h1_ne : (Submodule.Quotient.mk (1 : MvPolynomial σ K) : MvPolynomial σ K ⧸ 𝔪) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, mem_coordVarIdeal_univ_iff_coeff_zero]; simp
  refine le_antisymm (sSup_le ?_) bot_le
  rintro _ ⟨r, ρ, s, hH, rfl⟩
  have hsum_dim := hH.finrank_eq_sum 1
  obtain ⟨e, he⟩ := hH
  have he1_ne : e (Submodule.Quotient.mk 1) ≠ 0 := fun h0 ↦ h1_ne <| e.injective <| by
    rw [map_zero]; exact h0
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, e (Submodule.Quotient.mk 1) i₀ ≠ 0 := by
    by_contra! hall; exact he1_ne (funext hall)
  have hmem0 : e (Submodule.Quotient.mk 1) i₀ ∈ (ρ i₀).piece (0 - s i₀) :=
    (he 0 _).mp (mk_mem_quotientZGradedPiece 𝔪 (by simpa using C_mem_zGradedPiece (1 : K))) i₀
  have hs_nonpos : s i₀ ≤ 0 := by
    by_contra! hs_pos
    have hbot : zGradedPiece K σ (0 - s i₀) = ⊥ := zGradedPiece_of_neg (by omega)
    have hp0 : ((e (Submodule.Quotient.mk 1) i₀).val : MvPolynomial σ K) = 0 := by
      have hm := (ρ i₀).mem_piece_iff.mp hmem0; rwa [hbot, Submodule.mem_bot] at hm
    exact hi₀ (GradedAlgRetract.RetractModule.ext (Subtype.ext hp0))
  have hk0 : (ρ i₀).zRank = 0 := by
    by_contra hk_ne
    have hk_pos : 0 < (ρ i₀).zRank := Nat.pos_of_ne_zero hk_ne
    have hdim1 : Module.finrank K (𝒬 1) = 0 := by rw [h𝒬1]; exact finrank_bot K _
    have hsum0 : ∑ i : Fin r, Module.finrank K ((ρ i).piece (1 - s i)) = 0 :=
      hsum_dim.symm.trans hdim1
    have hpiece0 := Finset.sum_eq_zero_iff.mp hsum0 i₀ (Finset.mem_univ i₀)
    rw [(ρ i₀).finrank_piece_zGradedPiece (1 - s i₀)] at hpiece0
    let α₀ : Fin (ρ i₀).zRank →₀ ℕ := Finsupp.single ⟨0, hk_pos⟩ (1 - s i₀).toNat
    have hα₀ : (∑ j : Fin (ρ i₀).zRank, (α₀ j : ℤ)) = 1 - s i₀ := by
      rw [← Finsupp.sum_fintype α₀ (fun _ n ↦ (n : ℤ)) (fun _ ↦ rfl),
        Finsupp.sum_single_index rfl]; omega
    have hfin : Finite {α : Fin (ρ i₀).zRank →₀ ℕ // (∑ j, α j : ℤ) = 1 - s i₀} := by
      have hsub : {α : Fin (ρ i₀).zRank →₀ ℕ | (∑ j, α j : ℤ) = 1 - s i₀} ⊆
          {α : Fin (ρ i₀).zRank →₀ ℕ |
            Finsupp.weight (1 : Fin (ρ i₀).zRank → ℕ) α = (1 - s i₀).toNat} := by
        intro α hα
        rw [Set.mem_ofPred_eq, Finsupp.weight_apply, Finsupp.sum_fintype α _ (fun _ ↦ rfl)]
        simp only [Pi.one_apply, smul_eq_mul, mul_one]
        have hcast : ((∑ j, α j : ℕ) : ℤ) = ∑ j, (α j : ℤ) := Nat.cast_sum _ _
        have hα' : (∑ j, (α j : ℤ)) = 1 - s i₀ := hα; omega
      exact ((Finsupp.finite_of_nat_weight_eq (1 : Fin (ρ i₀).zRank → ℕ)
        (fun _ ↦ one_ne_zero) (1 - s i₀).toNat).subset hsub).to_subtype
    have hpos_card : 0 < Nat.card {α : Fin (ρ i₀).zRank →₀ ℕ // (∑ j, α j : ℤ) = 1 - s i₀} :=
      @Nat.card_pos _ ⟨⟨α₀, hα₀⟩⟩ hfin
    omega
  rw [decompHilbertDepth_eq_iInf]
  exact (iInf_le _ i₀).trans
    (((ρ i₀).mvPolyGradedDepth_retractModule_zGradedPiece).trans_le (by simp [hk0]))

/-- Over `[Field K] [Finite σ]`, `MvPolynomial σ K ⧸ coordVarIdeal K Set.univ` has
`multigradedHilbertDepth` equal to `0`. -/
@[simp, grind =] theorem multigradedHilbertDepth_quotient_coordVarIdeal_univ {K : Type u}
    (σ : Type v) [Field K] [Finite σ] :
    multigradedHilbertDepth (quotientMultigradedPiece (multigradedPiece K σ)
      (coordVarIdeal K (Set.univ : Set σ))) = 0 := by
  classical
  let 𝔪 : Ideal (MvPolynomial σ K) := coordVarIdeal K (Set.univ : Set σ)
  let _ : DirectSum.Decomposition (quotientMultigradedPiece (multigradedPiece K σ) 𝔪) :=
    quotientDecomposition (isMonomialIdeal_coordVarIdeal K _).isHomogeneous_multigradedPiece
  refine le_antisymm ?_ bot_le
  exact (multigradedHilbertDepth_le_zHilbertDepth_coarsen _).trans_eq
    (by rw [coarsenMultigradedPiece_quotientMultigradedPiece,
      coarsenMultigradedPiece_multigradedPiece, zHilbertDepth_quotient_coordVarIdeal_univ])

/-- Non-coordinate $\mathbb{Z}$-graded retract `X 0 ↦ X 0 + X 1, X 1 ↦ 0` on `ℚ[X₀, X₁]`. -/
noncomputable def diagonalZRetract : GradedAlgRetract (zGradedPiece ℚ (Fin 2)) where
  endomorphism := aeval (![X 0 + X 1, 0] : Fin 2 → MvPolynomial (Fin 2) ℚ)
  idem := algHom_ext fun i ↦ by fin_cases i <;> simp
  map_mem _ _ hp := by
    rw [zGradedPiece_def, mem_weightedHomogeneousSubmodule] at hp ⊢
    exact IsWeightedHomogeneous.aeval hp fun i ↦ by
      fin_cases i
      · exact (mem_weightedHomogeneousSubmodule ℚ _ _ _).mp
          ((zGradedPiece ℚ (Fin 2) 1).add_mem (X_mem_zGradedPiece 0) (X_mem_zGradedPiece 1))
      · exact (mem_weightedHomogeneousSubmodule ℚ _ _ _).mp (zGradedPiece ℚ (Fin 2) 1).zero_mem

/-- `diagonalZRetract` has `zRank = 1`. -/
@[simp, grind =] theorem zRank_diagonalZRetract : diagonalZRetract.zRank = 1 := by
  let v₀ : zGradedPiece ℚ (Fin 2) 1 :=
    ⟨X 0 + X 1, (zGradedPiece ℚ (Fin 2) 1).add_mem (X_mem_zGradedPiece 0) (X_mem_zGradedPiece 1)⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 0 1))
      (congrArg Subtype.val h0)
    have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 :=
      fun heq ↦ by have := Finsupp.single_left_injective (by norm_num) heq; omega
    simp [v₀, X, coeff_monomial, hne] at hc
  have hrange : LinearMap.range diagonalZRetract.linearPart = Submodule.span ℚ {v₀} := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      have hu : u = (zGradedPieceOneBasis ℚ (Fin 2)).repr u 0 • zGradedPieceOneBasis ℚ (Fin 2) 0 +
          (zGradedPieceOneBasis ℚ (Fin 2)).repr u 1 • zGradedPieceOneBasis ℚ (Fin 2) 1 := by
        conv_lhs => rw [← (zGradedPieceOneBasis ℚ (Fin 2)).sum_repr u]
        rw [Fin.sum_univ_two]
      have h0 : diagonalZRetract.linearPart (zGradedPieceOneBasis ℚ (Fin 2) 0) = v₀ :=
        Subtype.ext (by simp [diagonalZRetract, v₀])
      have h1 : diagonalZRetract.linearPart (zGradedPieceOneBasis ℚ (Fin 2) 1) = 0 :=
        Subtype.ext (by simp [diagonalZRetract])
      rw [hu, map_add, map_smul, map_smul, h0, h1, smul_zero, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨v₀, Subtype.ext (by simp [diagonalZRetract, v₀])⟩
  rw [GradedAlgRetract.zRank_def, hrange, finrank_span_singleton hv₀_ne]

/-- Graded depth of `diagonalZRetract.RetractModule` equals `1`. -/
theorem mvPolyGradedDepth_diagonalZRetract :
    mvPolyGradedDepth ℚ (Fin 2) diagonalZRetract.RetractModule = 1 := by
  rw [diagonalZRetract.mvPolyGradedDepth_retractModule_zGradedPiece, zRank_diagonalZRetract,
    Nat.cast_one]

/-- `diagonalZRetract` is not a $\mathbb{Z}^{\mathrm{Fin}\,2}$-multigraded retract. -/
theorem not_exists_multigradedRetract_eq_diagonalZRetract :
    ¬ ∃ ρ : GradedAlgRetract (multigradedPiece ℚ (Fin 2)),
      ρ.endomorphism = diagonalZRetract.endomorphism := by
  rintro ⟨ρ, hρ⟩
  have hX0 : ρ.endomorphism (X 0) = X 0 + X 1 := by simp [hρ, diagonalZRetract]
  have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 :=
    fun heq ↦ by have := Finsupp.single_left_injective (by norm_num) heq; omega
  rcases ρ.endomorphism_X_eq_zero_or_self 0 with h0 | h1
  · have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 1 1))
      (h0.symm.trans hX0)
    simp [X, coeff_monomial, hne] at hc
  · have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 1 1))
      (h1.symm.trans hX0)
    simp [X, coeff_monomial] at hc

/-- Concrete witness: `zHilbertDepth` of `ℚ[X₀, X₁]` equals `2`. -/
theorem zHilbertDepth_rat_fin_two : zHilbertDepth (Fin 2) (zGradedPiece ℚ (Fin 2)) = 2 := by simp

/-- Concrete witness: `zHilbertDepth` of `ℚ[X₀, X₁] ⧸ (X₀, X₁)` equals `0`. -/
theorem zHilbertDepth_residue_rat_fin_two :
    zHilbertDepth (Fin 2) (quotientZGradedPiece (zGradedPiece ℚ (Fin 2))
      (coordVarIdeal ℚ (Set.univ : Set (Fin 2)))) = 0 := by simp

end EvaluationsAndWitnesses

end MvPolynomial
