module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Analysis.Normed.Module.BanachMazur

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.KadecSnobar

/-!
# Relative and Absolute Projection Constants of Normed Spaces

This module defines the relative projection constant `Submodule.relativeProjectionConstant`
($\lambda_{\mathbb{K}}(M, X) \in [0, \infty]$) of a linear subspace $M \subseteq X$ and the
absolute projection constant `NormedSpace.projectionConstant`
($\lambda_{\mathbb{K}}(E) \in [0, \infty]$) of a normed space $E$, and establishes their structural
calculus, Banach–Mazur stability via scaled $\ell_1$-pushout quotients, Kadec–Snobar universal
dimension bounds $\lambda_{\mathbb{K}}(E) \le \sqrt{\dim_{\mathbb{K}} E}$, and the exact evaluation
$\lambda_{\mathbb{K}}(\ell_\infty(I, \mathbb{K})) = 1$ via coordinatewise Hahn–Banach
$1$-injectivity.

Valuing both invariants in `ℝ≥0∞` avoids artificial truncation: an uncomplemented subspace has
relative projection constant `⊤`, the zero space has projection constant `0`, and every nontrivial
normed space has projection constant at least `1`.

## Main declarations

- `Submodule.relativeProjectionConstant`: relative projection constant
  `⨅ P : {P : X →L[𝕜] M // ∀ y : M, P y = y}, ‖(P : X →L[𝕜] M)‖ₑ` in `ℝ≥0∞`.
- `NormedSpace.projectionConstant`: absolute projection constant of `E : Type v`, taking the
  supremum of `(LinearMap.range j.toLinearMap).relativeProjectionConstant` over all normed
  `𝕜`-spaces `X : Type v` and linear isometric embeddings `j : E →ₗᵢ[𝕜] X`.
- `Submodule.relativeProjectionConstant_bot`, `Submodule.one_le_relativeProjectionConstant`,
  `Submodule.relativeProjectionConstant_top`, `NormedSpace.projectionConstant_subsingleton`,
  `NormedSpace.one_le_projectionConstant`: exact values on `{0}` and `⊤` and unit lower bounds on
  nontrivial spaces.
- `Submodule.relativeProjectionConstant_le_projectionConstant`,
  `LinearIsometryEquiv.projectionConstant_eq`: domination of relative projection constants by the
  absolute constant and isometric invariance.
- `ContinuousLinearEquiv.projectionConstant_le`,
  `NormedSpace.projectionConstant_le_banachMazurDist_mul`: multiplicative stability
  `λ(F) ≤ ‖T‖ₑ * ‖T⁻¹‖ₑ * λ(E)` via the scaled `ℓ_1`-pushout quotient `(E ×_c X) ⧸ {(e, -j(T e))}`
  and Banach–Mazur distance stability `λ(F) ≤ ENNReal.ofReal (d_BM(E, F)) * λ(E)`.
- `Submodule.relativeProjectionConstant_le_sqrt_finrank`,
  `NormedSpace.projectionConstant_le_sqrt_finrank`: universal Kadec–Snobar upper bounds
  `≤ ENNReal.ofReal √(Module.finrank 𝕜 ·)`.
- `Submodule.exists_extension_piLp_top`, `NormedSpace.projectionConstant_piLp_top`: metric
  extension property ($1$-injectivity) of finite `ℓ_∞` spaces `PiLp ∞ (fun _ : ι ↦ 𝕜)` and exact
  projection constant `λ(ℓ_∞(ι, 𝕜)) = 1` for nonempty finite `ι`.
- `NormedSpace.projectionConstant_piLp_top_fin_two`,
  `NormedSpace.exists_nontrivial_one_lt_relativeProjectionConstant`,
  `NormedSpace.exists_nontrivial_one_lt_projectionConstant`:
  positive (`= 1`) and negative (`> 1`, via the zero-sum hyperplane in `ℓ_1^3(ℝ)` with
  relative projection constant `≥ 4/3`) non-tautology witnesses on `[Nontrivial]` carriers.

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Ryll-Wojtaszczyk Formulas for bihomogeneous polynomials on the sphere*, arXiv:2411.12579
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Module Set TauCeti
open scoped ENNReal NNReal

universe u v w

namespace Submodule

section Relative

variable {𝕜 : Type u} {X : Type w} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The **relative projection constant** `λ_𝕜(M, X) ∈ ℝ≥0∞` of a `𝕜`-linear subspace `M ⊆ X`:
the infimum in `ℝ≥0∞` of the extended operator norm `‖P‖ₑ` over all continuous `𝕜`-linear
retractions `P : X →L[𝕜] M` satisfying `P y = y` for every `y : M` (equal to `⊤` when no continuous
linear retraction onto `M` exists). -/
noncomputable def relativeProjectionConstant (M : Submodule 𝕜 X) : ℝ≥0∞ :=
  ⨅ P : {P : X →L[𝕜] M // ∀ y : M, P y = y}, ‖(P : X →L[𝕜] M)‖ₑ

/-- Defining formula for `Submodule.relativeProjectionConstant`. -/
theorem relativeProjectionConstant_def (M : Submodule 𝕜 X) :
    M.relativeProjectionConstant =
      ⨅ P : {P : X →L[𝕜] M // ∀ y : M, P y = y}, ‖(P : X →L[𝕜] M)‖ₑ :=
  (rfl)

/-- Any continuous linear retraction `P : X →L[𝕜] M` onto `M` bounds
`M.relativeProjectionConstant` from above by `‖P‖ₑ`. -/
theorem relativeProjectionConstant_le_of_retraction {M : Submodule 𝕜 X} (P : X →L[𝕜] M)
    (hP : ∀ y : M, P y = y) : M.relativeProjectionConstant ≤ ‖P‖ₑ := by
  rw [relativeProjectionConstant_def]
  exact iInf_le (fun Q : {Q : X →L[𝕜] M // ∀ y : M, Q y = y} ↦ ‖(Q : X →L[𝕜] M)‖ₑ) ⟨P, hP⟩

/-- A lower bound `c ≤ M.relativeProjectionConstant` holds iff `c ≤ ‖P‖ₑ` for every continuous
linear retraction `P : X →L[𝕜] M`. -/
theorem le_relativeProjectionConstant_iff {M : Submodule 𝕜 X} {c : ℝ≥0∞} :
    c ≤ M.relativeProjectionConstant ↔
      ∀ P : X →L[𝕜] M, (∀ y : M, P y = y) → c ≤ ‖P‖ₑ := by
  rw [relativeProjectionConstant_def, le_iInf_iff]
  exact ⟨fun h P hP ↦ h ⟨P, hP⟩, fun h ⟨P, hP⟩ ↦ h P hP⟩

/-- Strict upper bound characterization for `Submodule.relativeProjectionConstant`. -/
theorem relativeProjectionConstant_lt_iff {M : Submodule 𝕜 X} {c : ℝ≥0∞} :
    M.relativeProjectionConstant < c ↔
      ∃ P : X →L[𝕜] M, (∀ y : M, P y = y) ∧ ‖P‖ₑ < c := by
  rw [relativeProjectionConstant_def, iInf_lt_iff]
  exact ⟨fun ⟨⟨P, hP⟩, hlt⟩ ↦ ⟨P, hP, hlt⟩, fun ⟨P, hP, hlt⟩ ↦ ⟨⟨P, hP⟩, hlt⟩⟩

/-- When no continuous linear retraction `X →L[𝕜] M` exists, the relative projection constant is
`⊤`. -/
theorem relativeProjectionConstant_eq_top_iff {M : Submodule 𝕜 X} :
    M.relativeProjectionConstant = ⊤ ↔ ¬ ∃ P : X →L[𝕜] M, ∀ y : M, P y = y := by
  rw [relativeProjectionConstant_def, iInf_eq_top]
  constructor
  · rintro h ⟨P, hP⟩
    exact eNorm_ne_top (h ⟨P, hP⟩)
  · rintro h ⟨P, hP⟩
    exact absurd ⟨P, hP⟩ h

/-- The zero subspace `{0}` has relative projection constant `0`. -/
@[simp, grind =]
theorem relativeProjectionConstant_bot : (⊥ : Submodule 𝕜 X).relativeProjectionConstant = 0 := by
  refine le_antisymm ?_ bot_le
  have h := relativeProjectionConstant_le_of_retraction (0 : X →L[𝕜] (⊥ : Submodule 𝕜 X))
    fun _ ↦ Subsingleton.elim _ _
  rwa [← ofReal_norm, norm_zero, ENNReal.ofReal_zero] at h

end Relative

section RelativeNormed

variable {𝕜 : Type u} {X : Type w} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every nontrivial subspace `M ⊆ X` has relative projection constant at least `1`. -/
theorem one_le_relativeProjectionConstant (M : Submodule 𝕜 X) [Nontrivial M] :
    1 ≤ M.relativeProjectionConstant := by
  rw [le_relativeProjectionConstant_iff]
  intro P hP
  obtain ⟨y, hy⟩ := exists_ne (0 : M)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h1 : 1 ≤ ‖P‖ := by
    have hPy : ‖y‖ ≤ ‖P‖ * ‖y‖ := by
      calc ‖y‖ = ‖P y‖ := by rw [hP y]
        _ ≤ ‖P‖ * ‖y‖ := P.le_opNorm y
    exact (le_mul_iff_one_le_left hy_pos).1 hPy
  rw [← ofReal_norm]
  exact ENNReal.one_le_ofReal.2 h1

/-- The full ambient space `⊤ : Submodule 𝕜 X` of a nontrivial normed space `X` has relative
projection constant `1`. -/
@[simp, grind =]
theorem relativeProjectionConstant_top [Nontrivial X] :
    (⊤ : Submodule 𝕜 X).relativeProjectionConstant = 1 := by
  have : Nontrivial (⊤ : Submodule 𝕜 X) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    exact ⟨0, ⟨x, Submodule.mem_top⟩, fun h ↦ hx (congrArg Subtype.val h.symm)⟩
  refine le_antisymm ?_ (one_le_relativeProjectionConstant ⊤)
  let P : X →L[𝕜] (⊤ : Submodule 𝕜 X) :=
    (ContinuousLinearMap.id 𝕜 X).codRestrict ⊤ fun _ ↦ Submodule.mem_top
  have hP_le : ‖P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      exact le_rfl
  refine (relativeProjectionConstant_le_of_retraction P fun _ ↦ Subtype.ext rfl).trans ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 hP_le

/-- Transport of `relativeProjectionConstant` under a linear isometric equivalence of ambient
spaces. -/
theorem relativeProjectionConstant_map_linearIsometryEquiv {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (M : Submodule 𝕜 X) (U : X ≃ₗᵢ[𝕜] Y) :
    (M.map U.toLinearEquiv.toLinearMap).relativeProjectionConstant =
      M.relativeProjectionConstant := by
  let M' : Submodule 𝕜 Y := M.map U.toLinearEquiv.toLinearMap
  let eM : M ≃ₗᵢ[𝕜] M' :=
    { toLinearEquiv := U.toLinearEquiv.submoduleMap M
      norm_map' := fun y ↦ U.norm_map y }
  have hle1 : M'.relativeProjectionConstant ≤ M.relativeProjectionConstant := by
    rw [le_relativeProjectionConstant_iff]
    intro P hP
    let P' : Y →L[𝕜] M' :=
      eM.toLinearIsometry.toContinuousLinearMap.comp
        (P.comp U.symm.toLinearIsometry.toContinuousLinearMap)
    have hP' : ∀ z : M', P' z = z := by
      rintro ⟨_, y, hy, rfl⟩
      apply Subtype.ext
      change U (P (U.symm (U y))) = U y
      rw [U.symm_apply_apply]
      exact congrArg U (congrArg Subtype.val (hP ⟨y, hy⟩))
    refine (relativeProjectionConstant_le_of_retraction P' hP').trans ?_
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun y ↦ ?_
    calc ‖P' y‖ = ‖eM (P (U.symm y))‖ := rfl
      _ = ‖P (U.symm y)‖ := eM.norm_map _
      _ ≤ ‖P‖ * ‖U.symm y‖ := P.le_opNorm _
      _ = ‖P‖ * ‖y‖ := by rw [U.symm.norm_map]
  have hle2 : M.relativeProjectionConstant ≤ M'.relativeProjectionConstant := by
    rw [le_relativeProjectionConstant_iff]
    intro Q hQ
    let Q' : X →L[𝕜] M :=
      eM.symm.toLinearIsometry.toContinuousLinearMap.comp
        (Q.comp U.toLinearIsometry.toContinuousLinearMap)
    have hQ' : ∀ y : M, Q' y = y := by
      intro y
      have hQy : Q (U y) = eM y := hQ (eM y)
      change eM.symm (Q (U y)) = y
      rw [hQy, eM.symm_apply_apply]
    refine (relativeProjectionConstant_le_of_retraction Q' hQ').trans ?_
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun x ↦ ?_
    calc ‖Q' x‖ = ‖eM.symm (Q (U x))‖ := rfl
      _ = ‖Q (U x)‖ := eM.symm.norm_map _
      _ ≤ ‖Q‖ * ‖U x‖ := Q.le_opNorm _
      _ = ‖Q‖ * ‖x‖ := by rw [U.norm_map]
  exact le_antisymm hle1 hle2

end RelativeNormed

end Submodule

namespace NormedSpace

section Absolute

variable (𝕜 : Type u) (E : Type v) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The **absolute projection constant** `λ_𝕜(E) ∈ ℝ≥0∞` of a normed `𝕜`-vector space `E : Type v`:
the supremum of `(LinearMap.range j.toLinearMap).relativeProjectionConstant` over all normed
`𝕜`-vector spaces `X : Type v` and all `𝕜`-linear isometric embeddings `j : E →ₗᵢ[𝕜] X`. -/
noncomputable def projectionConstant : ℝ≥0∞ :=
  ⨆ (X : Type v) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (j : E →ₗᵢ[𝕜] X),
    (LinearMap.range j.toLinearMap).relativeProjectionConstant

/-- Defining formula for `NormedSpace.projectionConstant`. -/
theorem projectionConstant_def :
    projectionConstant 𝕜 E =
      ⨆ (X : Type v) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (j : E →ₗᵢ[𝕜] X),
        (LinearMap.range j.toLinearMap).relativeProjectionConstant :=
  (rfl)

variable {𝕜 E}

/-- Upper bound characterization for `NormedSpace.projectionConstant`. -/
theorem projectionConstant_le_iff {c : ℝ≥0∞} :
    projectionConstant 𝕜 E ≤ c ↔
      ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] (j : E →ₗᵢ[𝕜] X),
        (LinearMap.range j.toLinearMap).relativeProjectionConstant ≤ c := by
  simp [projectionConstant_def]

/-- For every isometric embedding `j : E →ₗᵢ[𝕜] X` into a normed space `X : Type v`, the relative
projection constant of `j(E)` in `X` is at most `projectionConstant 𝕜 E`. -/
theorem relativeProjectionConstant_range_le_projectionConstant {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (j : E →ₗᵢ[𝕜] X) :
    (LinearMap.range j.toLinearMap).relativeProjectionConstant ≤ projectionConstant 𝕜 E :=
  projectionConstant_le_iff.1 le_rfl X j

/-- Every subsingleton normed space `{0}` has absolute projection constant `0`. -/
@[simp, grind =]
theorem projectionConstant_subsingleton [Subsingleton E] : projectionConstant 𝕜 E = 0 := by
  refine le_antisymm ?_ bot_le
  rw [projectionConstant_le_iff]
  intro X _ _ j
  have hbot : LinearMap.range j.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨e, rfl⟩
    rw [Subsingleton.elim e 0, map_zero]
  simp [hbot]

/-- Every nontrivial normed space `E` has absolute projection constant at least `1`. -/
theorem one_le_projectionConstant [Nontrivial E] : 1 ≤ projectionConstant 𝕜 E := by
  let j : E →ₗᵢ[𝕜] E := LinearIsometry.id
  have htop : LinearMap.range j.toLinearMap = ⊤ := LinearMap.range_id
  calc (1 : ℝ≥0∞) = (⊤ : Submodule 𝕜 E).relativeProjectionConstant :=
        Submodule.relativeProjectionConstant_top.symm
    _ = (LinearMap.range j.toLinearMap).relativeProjectionConstant := by rw [htop]
    _ ≤ projectionConstant 𝕜 E := relativeProjectionConstant_range_le_projectionConstant j

end Absolute

end NormedSpace

namespace Submodule

/-- **Relative vs. absolute projection constant.** For every subspace `M` of a normed `𝕜`-vector
space `X : Type v`, `M.relativeProjectionConstant ≤ NormedSpace.projectionConstant 𝕜 M`. -/
theorem relativeProjectionConstant_le_projectionConstant {𝕜 : Type u} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Submodule 𝕜 X) :
    M.relativeProjectionConstant ≤ NormedSpace.projectionConstant 𝕜 M := by
  have hrange : LinearMap.range M.subtypeₗᵢ.toLinearMap = M := M.range_subtype
  calc M.relativeProjectionConstant
      = (LinearMap.range M.subtypeₗᵢ.toLinearMap).relativeProjectionConstant := by rw [hrange]
    _ ≤ NormedSpace.projectionConstant 𝕜 M :=
        NormedSpace.relativeProjectionConstant_range_le_projectionConstant M.subtypeₗᵢ

end Submodule

namespace LinearIsometryEquiv

/-- **Isometric invariance of the absolute projection constant.** Any linear isometric equivalence
`U : E ≃ₗᵢ[𝕜] F` between normed spaces in the same universe preserves
`NormedSpace.projectionConstant`. -/
theorem projectionConstant_eq {𝕜 : Type u} {E F : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (U : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.projectionConstant 𝕜 E = NormedSpace.projectionConstant 𝕜 F := by
  have hle : ∀ {A B : Type v} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
      [NormedAddCommGroup B] [NormedSpace 𝕜 B], (A ≃ₗᵢ[𝕜] B) →
        NormedSpace.projectionConstant 𝕜 B ≤ NormedSpace.projectionConstant 𝕜 A := by
    intro A B _ _ _ _ V
    rw [NormedSpace.projectionConstant_le_iff]
    intro X _ _ j
    have hrange : LinearMap.range (j.comp V.toLinearIsometry).toLinearMap =
        LinearMap.range j.toLinearMap := by
      ext x
      simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨V a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨V.symm b, by simpa using hb⟩⟩
    rw [← hrange]
    exact NormedSpace.relativeProjectionConstant_range_le_projectionConstant
      (j.comp V.toLinearIsometry)
  exact le_antisymm (hle U.symm) (hle U)

end LinearIsometryEquiv

/-! ### Scaled `ℓ_1`-pushout quotient and Banach–Mazur stability -/

section Pushout

/-- Auxiliary carrier in `Type v` for the scaled `ℓ_1`-product `E ×_c X` equipped with the norm
`‖(e, x)‖ = ‖e‖ + c⁻¹ * ‖x‖`. -/
private structure ScaledProd (E X : Type v) : Type v where
  fst : E
  snd : X

private theorem scaledProd_ext {E X : Type v} {a b : ScaledProd E X}
    (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

private local instance scaledProdAddCommGroup {E X : Type v} [AddCommGroup E] [AddCommGroup X] :
    AddCommGroup (ScaledProd E X) where
  zero := ⟨0, 0⟩
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  zsmul z a := ⟨z • a.fst, z • a.snd⟩
  add_assoc a b d := scaledProd_ext (add_assoc a.fst b.fst d.fst) (add_assoc a.snd b.snd d.snd)
  zero_add a := scaledProd_ext (zero_add a.fst) (zero_add a.snd)
  add_zero a := scaledProd_ext (add_zero a.fst) (add_zero a.snd)
  nsmul_zero a := scaledProd_ext (zero_smul ℕ a.fst) (zero_smul ℕ a.snd)
  nsmul_succ n a := scaledProd_ext (succ_nsmul a.fst n) (succ_nsmul a.snd n)
  sub_eq_add_neg a b := scaledProd_ext (sub_eq_add_neg a.fst b.fst) (sub_eq_add_neg a.snd b.snd)
  zsmul_zero' a := scaledProd_ext (zero_smul ℤ a.fst) (zero_smul ℤ a.snd)
  zsmul_succ' n a := scaledProd_ext (SubNegMonoid.zsmul_succ' n a.fst)
    (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a := scaledProd_ext (SubNegMonoid.zsmul_neg' n a.fst)
    (SubNegMonoid.zsmul_neg' n a.snd)
  neg_add_cancel a := scaledProd_ext (neg_add_cancel a.fst) (neg_add_cancel a.snd)
  add_comm a b := scaledProd_ext (add_comm a.fst b.fst) (add_comm a.snd b.snd)

private local instance scaledProdModule {𝕜 : Type u} {E X : Type v} [Semiring 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup X] [Module 𝕜 X] :
    Module 𝕜 (ScaledProd E X) where
  smul r a := ⟨r • a.fst, r • a.snd⟩
  one_smul a := scaledProd_ext (one_smul 𝕜 a.fst) (one_smul 𝕜 a.snd)
  mul_smul r s a := scaledProd_ext (mul_smul r s a.fst) (mul_smul r s a.snd)
  smul_zero r := scaledProd_ext (smul_zero r) (smul_zero r)
  smul_add r a b := scaledProd_ext (smul_add r a.fst b.fst) (smul_add r a.snd b.snd)
  add_smul r s a := scaledProd_ext (add_smul r s a.fst) (add_smul r s a.snd)
  zero_smul a := scaledProd_ext (zero_smul 𝕜 a.fst) (zero_smul 𝕜 a.snd)

/-- Constructs the scaled `ℓ_1`-pushout quotient `Z = (E ×_c X) ⧸ {(e, -j(T e))}` in `Type v`
together with the isometric inclusion `ι₁ : E →ₗᵢ[𝕜] Z` and bounded pushout map `ι₂ : X →L[𝕜] Z`
satisfying `‖ι₂‖ ≤ ‖T⁻¹‖` and `ι₂ (j (T e)) = ι₁ e`. -/
private theorem exists_scaled_pushout_quotient {𝕜 : Type u} {E F X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : E ≃L[𝕜] F) (hTsymm_pos : 0 < ‖(T.symm : F →L[𝕜] E)‖) (j : F →ₗᵢ[𝕜] X) :
    ∃ (Z : Type v) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z)
      (ι₁ : E →ₗᵢ[𝕜] Z) (ι₂ : X →L[𝕜] Z),
      ‖ι₂‖ ≤ ‖(T.symm : F →L[𝕜] E)‖ ∧ ∀ e : E, ι₂ (j (T e)) = ι₁ e := by
  set c : ℝ := ‖(T.symm : F →L[𝕜] E)‖⁻¹
  have hc_pos : 0 < c := inv_pos.2 hTsymm_pos
  have hcinv : c⁻¹ = ‖(T.symm : F →L[𝕜] E)‖ := inv_inv _
  have hcinv_pos : 0 < c⁻¹ := inv_pos.2 hc_pos
  have hc_coercive : ∀ e : E, ‖e‖ ≤ c⁻¹ * ‖T e‖ := fun e ↦ by
    rw [hcinv]; simpa using (T.symm : F →L[𝕜] E).le_opNorm (T e)
  let N_S : AddGroupNorm (ScaledProd E X) :=
    { toFun := fun p ↦ ‖p.fst‖ + c⁻¹ * ‖p.snd‖
      map_zero' := by change ‖(0 : E)‖ + c⁻¹ * ‖(0 : X)‖ = 0; simp
      add_le' := fun p q ↦ by
        change ‖p.fst + q.fst‖ + c⁻¹ * ‖p.snd + q.snd‖ ≤
          (‖p.fst‖ + c⁻¹ * ‖p.snd‖) + (‖q.fst‖ + c⁻¹ * ‖q.snd‖)
        calc ‖p.fst + q.fst‖ + c⁻¹ * ‖p.snd + q.snd‖
            ≤ (‖p.fst‖ + ‖q.fst‖) + c⁻¹ * (‖p.snd‖ + ‖q.snd‖) := by
              gcongr <;> exact norm_add_le _ _
          _ = _ := by ring
      neg' := fun p ↦ by
        change ‖-p.fst‖ + c⁻¹ * ‖-p.snd‖ = ‖p.fst‖ + c⁻¹ * ‖p.snd‖; simp
      eq_zero_of_map_eq_zero' := fun p hp ↦ by
        change ‖p.fst‖ + c⁻¹ * ‖p.snd‖ = 0 at hp
        have h2 : 0 ≤ c⁻¹ * ‖p.snd‖ := mul_nonneg hcinv_pos.le (norm_nonneg p.snd)
        have h1 : ‖p.fst‖ = 0 := le_antisymm (by linarith [norm_nonneg p.fst]) (norm_nonneg p.fst)
        have h2' : ‖p.snd‖ = 0 :=
          (mul_eq_zero.1 (by linarith : c⁻¹ * ‖p.snd‖ = 0)).resolve_left hcinv_pos.ne'
        exact scaledProd_ext (norm_eq_zero.1 h1) (norm_eq_zero.1 h2') }
  let _ : NormedAddCommGroup (ScaledProd E X) := N_S.toNormedAddCommGroup
  have hnorm_S : ∀ p : ScaledProd E X, ‖p‖ = ‖p.fst‖ + c⁻¹ * ‖p.snd‖ := fun _ ↦ rfl
  let _ : NormedSpace 𝕜 (ScaledProd E X) :=
    { norm_smul_le := fun a p ↦ by
        rw [hnorm_S, hnorm_S]
        change ‖a • p.fst‖ + c⁻¹ * ‖a • p.snd‖ ≤ ‖a‖ * (‖p.fst‖ + c⁻¹ * ‖p.snd‖)
        rw [norm_smul, norm_smul]; exact le_of_eq (by ring) }
  let fstLin : ScaledProd E X →ₗ[𝕜] E :=
    { toFun := ScaledProd.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let fstL : ScaledProd E X →L[𝕜] E :=
    fstLin.mkContinuous 1 fun p ↦ by
      change ‖p.fst‖ ≤ 1 * ‖p‖; rw [one_mul, hnorm_S]
      linarith [mul_nonneg hcinv_pos.le (norm_nonneg p.snd)]
  let sndLin : ScaledProd E X →ₗ[𝕜] X :=
    { toFun := ScaledProd.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let sndL : ScaledProd E X →L[𝕜] X :=
    sndLin.mkContinuous c fun p ↦ by
      change ‖p.snd‖ ≤ c * ‖p‖
      rw [hnorm_S, mul_add, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      linarith [mul_nonneg hc_pos.le (norm_nonneg p.fst)]
  let φGraph : ScaledProd E X →L[𝕜] X :=
    j.toContinuousLinearMap.comp ((T : E →L[𝕜] F).comp fstL) + sndL
  let Nsub : Submodule 𝕜 (ScaledProd E X) := LinearMap.ker φGraph.toLinearMap
  have _ : IsClosed (Nsub : Set (ScaledProd E X)) := φGraph.isClosed_ker
  let Z : Type v := ScaledProd E X ⧸ Nsub
  let instG : NormedAddCommGroup Z := Submodule.Quotient.normedAddCommGroup Nsub
  let instS : NormedSpace 𝕜 Z := Submodule.Quotient.normedSpace Nsub 𝕜
  have hmem_N : ∀ p : ScaledProd E X, p ∈ Nsub ↔ p.snd = -j (T p.fst) := fun p ↦ by
    change j (T p.fst) + p.snd = 0 ↔ p.snd = -j (T p.fst)
    rw [add_comm, add_eq_zero_iff_eq_neg]
  let inlLin : E →ₗ[𝕜] ScaledProd E X :=
    { toFun := fun e ↦ ⟨e, 0⟩
      map_add' := fun _ _ ↦ scaledProd_ext rfl (add_zero 0).symm
      map_smul' := fun a _ ↦ scaledProd_ext rfl (smul_zero a).symm }
  let ι₁ : E →ₗᵢ[𝕜] Z :=
    { toLinearMap := Nsub.mkQ.comp inlLin
      norm_map' := fun e₀ ↦ le_antisymm
        ((Submodule.Quotient.norm_mk_le Nsub ⟨e₀, 0⟩).trans_eq (by simp [hnorm_S])) <|
        (QuotientAddGroup.le_norm_iff (S := Nsub.toAddSubgroup)
          (x := Submodule.Quotient.mk ⟨e₀, 0⟩)).2 fun m hm ↦ by
          have hdiff : m - ⟨e₀, 0⟩ ∈ Nsub := by
            rw [← Submodule.Quotient.mk_eq_zero]
            change Nsub.mkQ (m - ⟨e₀, 0⟩) = 0; rw [LinearMap.map_sub, sub_eq_zero]; exact hm
          have hmsnd : m.snd = -j (T (m.fst - e₀)) := by
            rw [hmem_N] at hdiff; change m.snd - 0 = -j (T (m.fst - e₀)) at hdiff; simpa using hdiff
          calc ‖e₀‖ = ‖m.fst - (m.fst - e₀)‖ := by abel_nf
            _ ≤ ‖m.fst‖ + ‖m.fst - e₀‖ := norm_sub_le _ _
            _ ≤ ‖m.fst‖ + c⁻¹ * ‖T (m.fst - e₀)‖ := by gcongr; exact hc_coercive (m.fst - e₀)
            _ = ‖m‖ := by rw [hnorm_S m, hmsnd, norm_neg, j.norm_map] }
  let inrLin : X →ₗ[𝕜] ScaledProd E X :=
    { toFun := fun x ↦ ⟨0, x⟩
      map_add' := fun _ _ ↦ scaledProd_ext (add_zero 0).symm rfl
      map_smul' := fun a _ ↦ scaledProd_ext (smul_zero a).symm rfl }
  let inrL : X →L[𝕜] ScaledProd E X :=
    inrLin.mkContinuous c⁻¹ fun x ↦ by
      change ‖(⟨0, x⟩ : ScaledProd E X)‖ ≤ c⁻¹ * ‖x‖; simp [hnorm_S]
  let ι₂ : X →L[𝕜] Z := Nsub.mkQL.comp inrL
  have hι₂_norm : ‖ι₂‖ ≤ ‖(T.symm : F →L[𝕜] E)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦
      (Submodule.Quotient.norm_mk_le Nsub ⟨0, x⟩).trans_eq (by simp [hnorm_S, hcinv])
  have hι_intertwine : ∀ e : E, ι₂ (j (T e)) = ι₁ e := fun e ↦ by
    change Nsub.mkQ ⟨0, j (T e)⟩ = Nsub.mkQ ⟨e, 0⟩
    rw [← sub_eq_zero, ← LinearMap.map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, hmem_N]
    change j (T e) - 0 = -j (T (0 - e)); simp
  exact ⟨Z, instG, instS, ι₁, ι₂, hι₂_norm, hι_intertwine⟩

namespace ContinuousLinearEquiv

/-- **Multiplicative stability of the absolute projection constant.** For every topological
`𝕜`-linear isomorphism `T : E ≃L[𝕜] F` between normed spaces `E, F : Type v`,
`λ_𝕜(F) ≤ ‖T‖ₑ * ‖T⁻¹‖ₑ * λ_𝕜(E)`.

The proof constructs the scaled `ℓ_1`-pushout quotient `Z = (E ×_c X) ⧸ {(e, -j(T e)) : e ∈ E}`
inside `Type v`, into which `E` embeds isometrically via `e ↦ [(e, 0)]` while `X → Z`,
`x ↦ [(0, x)]` has operator norm at most `‖T⁻¹‖` and intertwines `j ∘ T` with `ι₁`. -/
theorem projectionConstant_le {𝕜 : Type u} {E F : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E ≃L[𝕜] F) :
    NormedSpace.projectionConstant 𝕜 F ≤
      ‖(T : E →L[𝕜] F)‖ₑ * ‖(T.symm : F →L[𝕜] E)‖ₑ * NormedSpace.projectionConstant 𝕜 E := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hF : Subsingleton F := T.symm.injective.subsingleton
    simp [NormedSpace.projectionConstant_subsingleton]
  have hF : Nontrivial F := by
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    exact ⟨0, T e, fun h0 ↦ he (T.injective (by simpa using h0.symm))⟩
  have hT_pos : 0 < ‖(T : E →L[𝕜] F)‖ := by
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have hTe : (T : E →L[𝕜] F) e ≠ 0 := fun h0 ↦ he (T.injective (by simpa using h0))
    by_contra! hnonpos
    linarith [norm_pos_iff.2 hTe, (T : E →L[𝕜] F).le_opNorm e,
      mul_nonpos_of_nonpos_of_nonneg hnonpos (norm_pos_iff.2 he).le]
  have hTsymm_pos : 0 < ‖(T.symm : F →L[𝕜] E)‖ := by
    obtain ⟨y, hy⟩ := exists_ne (0 : F)
    have hy' : (T.symm : F →L[𝕜] E) y ≠ 0 := fun h0 ↦ hy (T.symm.injective (by simpa using h0))
    by_contra! hnonpos
    linarith [norm_pos_iff.2 hy', (T.symm : F →L[𝕜] E).le_opNorm y,
      mul_nonpos_of_nonpos_of_nonneg hnonpos (norm_pos_iff.2 hy).le]
  rw [NormedSpace.projectionConstant_le_iff]
  intro X _ _ j
  obtain ⟨Z, instG, instS, ι₁, ι₂, hι₂_norm, hι_intertwine⟩ :=
    exists_scaled_pushout_quotient T hTsymm_pos j
  let _ : NormedAddCommGroup Z := instG
  let _ : NormedSpace 𝕜 Z := instS
  -- Any retraction `R : Z →L[𝕜] range ι₁` induces `P = j_range ∘ T ∘ ι₁_range⁻¹ ∘ R ∘ ι₂`.
  let e_ι₁ : E ≃ₗᵢ[𝕜] LinearMap.range ι₁.toLinearMap := ι₁.equivRange
  let e_j : F ≃ₗᵢ[𝕜] LinearMap.range j.toLinearMap := j.equivRange
  have hmain : (LinearMap.range j.toLinearMap).relativeProjectionConstant ≤
      ‖(T : E →L[𝕜] F)‖ₑ * ‖(T.symm : F →L[𝕜] E)‖ₑ *
        (LinearMap.range ι₁.toLinearMap).relativeProjectionConstant := by
    by_cases hR_top : (LinearMap.range ι₁.toLinearMap).relativeProjectionConstant = ⊤
    · rw [hR_top]
      have hprod_ne_zero : ‖(T : E →L[𝕜] F)‖ₑ * ‖(T.symm : F →L[𝕜] E)‖ₑ ≠ 0 := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact (ENNReal.ofReal_pos.2 (mul_pos hT_pos hTsymm_pos)).ne'
      rw [ENNReal.mul_top hprod_ne_zero]
      exact le_top
    · have hstep : ∀ R : Z →L[𝕜] LinearMap.range ι₁.toLinearMap,
          (∀ y : LinearMap.range ι₁.toLinearMap, R y = y) →
            (LinearMap.range j.toLinearMap).relativeProjectionConstant ≤
              ‖(T : E →L[𝕜] F)‖ₑ * ‖(T.symm : F →L[𝕜] E)‖ₑ * ‖R‖ₑ := by
        intro R hR
        let P : X →L[𝕜] LinearMap.range j.toLinearMap :=
          e_j.toLinearIsometry.toContinuousLinearMap.comp
            ((T : E →L[𝕜] F).comp
              (e_ι₁.symm.toLinearIsometry.toContinuousLinearMap.comp (R.comp ι₂)))
        have hP_retract : ∀ y : LinearMap.range j.toLinearMap, P y = y := by
          rintro ⟨_, f, rfl⟩
          obtain ⟨e, rfl⟩ := T.surjective f
          apply Subtype.ext
          change j (T (e_ι₁.symm (R (ι₂ (j (T e)))))) = j (T e)
          rw [hι_intertwine e]
          have hRe : R (ι₁ e) = e_ι₁ e := hR (e_ι₁ e)
          rw [hRe, e_ι₁.symm_apply_apply]
        refine (Submodule.relativeProjectionConstant_le_of_retraction P hP_retract).trans ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (norm_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        calc ‖P x‖
            = ‖e_j (T (e_ι₁.symm (R (ι₂ x))))‖ := rfl
          _ = ‖T (e_ι₁.symm (R (ι₂ x)))‖ := e_j.norm_map _
          _ ≤ ‖(T : E →L[𝕜] F)‖ * ‖e_ι₁.symm (R (ι₂ x))‖ := (T : E →L[𝕜] F).le_opNorm _
          _ = ‖(T : E →L[𝕜] F)‖ * ‖R (ι₂ x)‖ := by rw [e_ι₁.symm.norm_map]
          _ ≤ ‖(T : E →L[𝕜] F)‖ * (‖R‖ * ‖ι₂ x‖) := by
              gcongr
              exact R.le_opNorm _
          _ ≤ ‖(T : E →L[𝕜] F)‖ * (‖R‖ * (‖(T.symm : F →L[𝕜] E)‖ * ‖x‖)) := by
              gcongr
              exact (ι₂.le_opNorm x).trans (mul_le_mul_of_nonneg_right hι₂_norm (norm_nonneg x))
          _ = ‖(T : E →L[𝕜] F)‖ * ‖(T.symm : F →L[𝕜] E)‖ * ‖R‖ * ‖x‖ := by ring
      set α : ℝ≥0∞ := ‖(T : E →L[𝕜] F)‖ₑ * ‖(T.symm : F →L[𝕜] E)‖ₑ
      have hα_pos : α ≠ 0 := by
        dsimp [α]
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact (ENNReal.ofReal_pos.2 (mul_pos hT_pos hTsymm_pos)).ne'
      have hα_top : α ≠ ⊤ := ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top
      rw [mul_comm α, ← ENNReal.div_le_iff_le_mul (Or.inl hα_pos) (Or.inl hα_top),
        Submodule.le_relativeProjectionConstant_iff]
      intro R hR
      rw [ENNReal.div_le_iff_le_mul (Or.inl hα_pos) (Or.inl hα_top), mul_comm]
      exact hstep R hR
  refine hmain.trans ?_
  gcongr
  exact NormedSpace.relativeProjectionConstant_range_le_projectionConstant ι₁

end ContinuousLinearEquiv

end Pushout

namespace NormedSpace

/-- **Banach–Mazur stability of the absolute projection constant.** Whenever two normed spaces
`E, F : Type v` are topologically isomorphic (`Nonempty (E ≃L[𝕜] F)`),
`λ_𝕜(F) ≤ ENNReal.ofReal (banachMazurDist 𝕜 E F) * λ_𝕜(E)`. -/
theorem projectionConstant_le_banachMazurDist_mul {𝕜 : Type u} {E F : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (h : Nonempty (E ≃L[𝕜] F)) :
    projectionConstant 𝕜 F ≤ ENNReal.ofReal (banachMazurDist 𝕜 E F) * projectionConstant 𝕜 E := by
  have : Nonempty (E ≃L[𝕜] F) := h
  by_cases hE_top : projectionConstant 𝕜 E = ⊤
  · rcases subsingleton_or_nontrivial E with hsub | hnt
    · simp [projectionConstant_subsingleton] at hE_top
    · have h1 : 1 ≤ banachMazurDist 𝕜 E F := one_le_banachMazurDist h
      have hpos : ENNReal.ofReal (banachMazurDist 𝕜 E F) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le h1)).ne'
      rw [hE_top, ENNReal.mul_top hpos]
      exact le_top
  · rw [banachMazurDist_def, ENNReal.ofReal_iInf]
    have hcongr : (⨅ T : E ≃L[𝕜] F, ENNReal.ofReal (‖(T : E →L[𝕜] F)‖ * ‖(T.symm : F →L[𝕜] E)‖)) =
        ⨅ T : E ≃L[𝕜] F, ‖(T : E →L[𝕜] F)‖ₑ * ‖(T.symm : F →L[𝕜] E)‖ₑ := by
      refine iInf_congr fun T ↦ ?_
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    rw [hcongr, ENNReal.iInf_mul fun htop ↦ absurd htop hE_top]
    exact le_iInf fun T ↦ T.projectionConstant_le

end NormedSpace

/-! ### Kadec–Snobar universal bounds -/

section KadecSnobarBounds

variable {𝕜 : Type u} [RCLike 𝕜]

/-- **Kadec–Snobar bound for relative projection constants.** Over `𝕜 ∈ {ℝ, ℂ}`, every
finite-dimensional subspace `M` of a normed `𝕜`-vector space `X` satisfies
`M.relativeProjectionConstant ≤ ENNReal.ofReal √(Module.finrank 𝕜 M)`. -/
theorem Submodule.relativeProjectionConstant_le_sqrt_finrank {X : Type w}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Submodule 𝕜 X) [FiniteDimensional 𝕜 M] :
    M.relativeProjectionConstant ≤ ENNReal.ofReal √(Module.finrank 𝕜 M) := by
  obtain ⟨P, hP, hPnorm⟩ := M.exists_projection_norm_le_sqrt_finrank
  refine (Submodule.relativeProjectionConstant_le_of_retraction P hP).trans ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hPnorm

/-- **Kadec–Snobar bound for absolute projection constants.** Over `𝕜 ∈ {ℝ, ℂ}`, every
finite-dimensional normed `𝕜`-vector space `E : Type v` satisfies
`NormedSpace.projectionConstant 𝕜 E ≤ ENNReal.ofReal √(Module.finrank 𝕜 E) < ⊤`. -/
theorem NormedSpace.projectionConstant_le_sqrt_finrank (E : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    projectionConstant 𝕜 E ≤ ENNReal.ofReal √(Module.finrank 𝕜 E) := by
  rw [projectionConstant_le_iff]
  intro X _ _ j
  have : FiniteDimensional 𝕜 (LinearMap.range j.toLinearMap) :=
    j.equivRange.toLinearEquiv.finiteDimensional
  have hdim : Module.finrank 𝕜 (LinearMap.range j.toLinearMap) = Module.finrank 𝕜 E :=
    j.equivRange.symm.toLinearEquiv.finrank_eq
  rw [← hdim]
  exact (LinearMap.range j.toLinearMap).relativeProjectionConstant_le_sqrt_finrank

/-- Every finite-dimensional normed space over `ℝ` or `ℂ` has finite absolute projection
constant (`< ⊤`). -/
theorem NormedSpace.projectionConstant_lt_top_of_finiteDimensional (E : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    projectionConstant 𝕜 E < ⊤ :=
  (projectionConstant_le_sqrt_finrank E).trans_lt ENNReal.ofReal_lt_top

end KadecSnobarBounds

/-! ### Metric extension ($1$-injectivity) and exact projection constant of finite `ℓ_∞` spaces -/

section LInfty

variable {𝕜 : Type u} [RCLike 𝕜]

/-- **Metric extension property ($1$-injectivity) of finite `ℓ_∞` spaces.** For every finite index
type `ι`, every seminormed `𝕜`-vector space `X`, every subspace `M ⊆ X`, and every continuous
`𝕜`-linear operator `T : M →L[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜)`, there exists a continuous `𝕜`-linear
operator `T̃ : X →L[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜)` extending `T` (`T̃ y = T y` for all `y : M`) with
exact norm preservation `‖T̃‖ = ‖T‖`. -/
theorem Submodule.exists_extension_piLp_top {ι : Type*} [Fintype ι] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Submodule 𝕜 X)
    (T : M →L[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜)) :
    ∃ T' : X →L[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜), (∀ y : M, T' y = T y) ∧ ‖T'‖ = ‖T‖ := by
  let π : ι → StrongDual 𝕜 (PiLp ∞ (fun _ : ι ↦ 𝕜)) := fun i ↦ PiLp.proj ∞ (fun _ : ι ↦ 𝕜) i
  have hπ : ∀ (i : ι) (u : PiLp ∞ (fun _ : ι ↦ 𝕜)), ‖π i u‖ ≤ ‖u‖ := fun i u ↦
    PiLp.norm_apply_le u i
  choose g hg hgnorm using fun i ↦ exists_extension_norm_eq M ((π i).comp T)
  have hg_le : ∀ i, ‖g i‖ ≤ ‖T‖ := by
    intro i
    rw [hgnorm i]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ ?_
    exact (hπ i (T y)).trans (T.le_opNorm y)
  let T'_lin : X →ₗ[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜) :=
    (WithLp.linearEquiv ∞ 𝕜 (ι → 𝕜)).symm.toLinearMap.comp (LinearMap.pi fun i ↦ (g i).toLinearMap)
  have hT'_bound : ∀ x : X, ‖T'_lin x‖ ≤ ‖T‖ * ‖x‖ := by
    intro x
    rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [mul_nonneg (norm_nonneg T) (norm_nonneg x)]
    · refine ciSup_le fun i ↦ ?_
      change ‖g i x‖ ≤ ‖T‖ * ‖x‖
      exact ((g i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hg_le i) (norm_nonneg x))
  let T' : X →L[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜) := T'_lin.mkContinuous ‖T‖ hT'_bound
  have hT'_ext : ∀ y : M, T' y = T y := by
    intro y
    ext i
    change g i y = T y i
    exact hg i y
  refine ⟨T', hT'_ext, le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _) ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T') fun y ↦ ?_
  rw [← hT'_ext y]
  exact T'.le_opNorm y

/-- **Norm-one retraction onto isometric copies of finite `ℓ_∞` spaces.** Every isometric image of
`PiLp ∞ (fun _ : ι ↦ 𝕜)` in a normed `𝕜`-vector space `X` admits a continuous linear retraction of
operator norm at most `1`. -/
theorem Submodule.exists_retraction_range_piLp_top {ι : Type*} [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (j : PiLp ∞ (fun _ : ι ↦ 𝕜) →ₗᵢ[𝕜] X) :
    ∃ P : X →L[𝕜] LinearMap.range j.toLinearMap,
      (∀ y : LinearMap.range j.toLinearMap, P y = y) ∧ ‖P‖ ≤ 1 := by
  let M : Submodule 𝕜 X := LinearMap.range j.toLinearMap
  let e : PiLp ∞ (fun _ : ι ↦ 𝕜) ≃ₗᵢ[𝕜] M := j.equivRange
  obtain ⟨T', hT', hT'norm⟩ := M.exists_extension_piLp_top
    e.symm.toLinearIsometry.toContinuousLinearMap
  let P : X →L[𝕜] M := e.toLinearIsometry.toContinuousLinearMap.comp T'
  refine ⟨P, fun y ↦ ?_, ?_⟩
  · change e (T' y) = y
    rw [hT' y]
    exact e.apply_symm_apply y
  · calc ‖P‖ ≤ ‖e.toLinearIsometry.toContinuousLinearMap‖ * ‖T'‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := by
          gcongr
          · exact e.toLinearIsometry.norm_toContinuousLinearMap_le
          · rw [hT'norm]
            exact e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      _ = 1 := one_mul 1

/-- **Exact absolute projection constant of finite `ℓ_∞` spaces.** For every nonempty finite index
type `ι` and `𝕜 ∈ {ℝ, ℂ}`, `NormedSpace.projectionConstant 𝕜 (PiLp ∞ (fun _ : ι ↦ 𝕜)) = 1`. -/
@[simp]
theorem NormedSpace.projectionConstant_piLp_top {ι : Type v} [Fintype ι] [Nonempty ι] :
    projectionConstant 𝕜 (PiLp ∞ (fun _ : ι ↦ 𝕜)) = 1 := by
  have : Nontrivial (PiLp ∞ (fun _ : ι ↦ 𝕜)) := by
    let i₀ : ι := Classical.arbitrary ι
    refine ⟨0, WithLp.toLp ∞ (fun _ ↦ 1), fun h ↦ ?_⟩
    have hi := congrArg (fun u : PiLp ∞ (fun _ : ι ↦ 𝕜) ↦ u i₀) h
    exact zero_ne_one hi
  refine le_antisymm ?_ one_le_projectionConstant
  rw [projectionConstant_le_iff]
  intro X _ _ j
  obtain ⟨P, hP, hPnorm⟩ := Submodule.exists_retraction_range_piLp_top j
  refine (Submodule.relativeProjectionConstant_le_of_retraction P hP).trans ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 hPnorm

end LInfty

namespace NormedSpace

section Witnesses

/-- **Positive `[Nontrivial]` witness (`= 1`).** On the nontrivial planar supremum space
`PiLp ∞ (fun _ : Fin 2 ↦ ℝ)`, the absolute projection constant equals `1`. -/
theorem projectionConstant_piLp_top_fin_two :
    NormedSpace.projectionConstant ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) = 1 :=
  projectionConstant_piLp_top

/-- **Negative `[Nontrivial]` witness (`> 1`).** In `ℓ_1^3(ℝ)` (`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`), the
two-dimensional zero-sum hyperplane `M = ker (x₀ + x₁ + x₂)` is `[Nontrivial]` and has relative
projection constant at least `4 / 3 > 1` (in particular `≠ 1`). -/
theorem exists_nontrivial_one_lt_relativeProjectionConstant :
    ∃ M : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)),
      Nontrivial M ∧ 1 < M.relativeProjectionConstant := by
  let φ_base : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0 + x 1 + x 2
      map_add' := fun x y ↦ by dsimp; ring
      map_smul' := fun r x ↦ by dsimp; ring }
  let φ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) →ₗ[ℝ] ℝ :=
    φ_base.comp (WithLp.linearEquiv 1 ℝ (Fin 3 → ℝ)).toLinearMap
  let M : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := LinearMap.ker φ
  have hmem (u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : u ∈ M ↔ u.ofLp 0 + u.ofLp 1 + u.ofLp 2 = 0 :=
    Iff.rfl
  let v₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 1 ![1, -1, 0]
  have hv₀M : v₀ ∈ M := by rw [hmem]; norm_num [v₀]
  have hnt : Nontrivial M := ⟨⟨0, ⟨v₀, hv₀M⟩, fun h ↦ by
    have := congrArg (fun z : M ↦ z.val.ofLp 0) h
    norm_num [v₀] at this⟩⟩
  refine ⟨M, hnt, lt_of_lt_of_le (ENNReal.one_lt_ofReal.2 (by norm_num : (1 : ℝ) < 4 / 3)) ?_⟩
  rw [Submodule.le_relativeProjectionConstant_iff]
  intro P hP
  let e₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 1 ![1, 0, 0]
  let e₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 1 ![0, 1, 0]
  let e₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 1 ![0, 0, 1]
  have he₀ : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]; norm_num [e₀]
  have he₁ : ‖e₁‖ = 1 := by rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]; norm_num [e₁]
  have he₂ : ‖e₂‖ = 1 := by rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]; norm_num [e₂]
  have hdiff01 : e₀ - e₁ ∈ M := by rw [hmem]; norm_num [e₀, e₁]
  have hdiff02 : e₀ - e₂ ∈ M := by rw [hmem]; norm_num [e₀, e₂]
  have hP01 : (P e₀).val - (P e₁).val = e₀ - e₁ := by
    have := congrArg Subtype.val (hP ⟨e₀ - e₁, hdiff01⟩)
    rwa [map_sub, Submodule.coe_sub] at this
  have hP02 : (P e₀).val - (P e₂).val = e₀ - e₂ := by
    have := congrArg Subtype.val (hP ⟨e₀ - e₂, hdiff02⟩)
    rwa [map_sub, Submodule.coe_sub] at this
  set u₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := (P e₀).val
  set u₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := (P e₁).val
  set u₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := (P e₂).val
  set a := u₀.ofLp 0; set b := u₀.ofLp 1; set c := u₀.ofLp 2
  have habc : a + b + c = 0 := (hmem u₀).1 (P e₀).property
  have hu₁0 : u₁.ofLp 0 = a - 1 := by
    have := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 0) hP01
    change a - u₁.ofLp 0 = 1 - 0 at this; linarith
  have hu₁1 : u₁.ofLp 1 = b + 1 := by
    have := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 1) hP01
    change b - u₁.ofLp 1 = 0 - 1 at this; linarith
  have hu₁2 : u₁.ofLp 2 = c := by
    have := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 2) hP01
    change c - u₁.ofLp 2 = 0 - 0 at this; linarith
  have hu₂0 : u₂.ofLp 0 = a - 1 := by
    have := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 0) hP02
    change a - u₂.ofLp 0 = 1 - 0 at this; linarith
  have hu₂1 : u₂.ofLp 1 = b := by
    have := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 1) hP02
    change b - u₂.ofLp 1 = 0 - 0 at this; linarith
  have hu₂2 : u₂.ofLp 2 = c + 1 := by
    have := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 2) hP02
    change c - u₂.ofLp 2 = 0 - 1 at this; linarith
  have hnorm_sum : (4 : ℝ) ≤ ‖u₀‖ + ‖u₁‖ + ‖u₂‖ := by
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, hu₁0, hu₁1, hu₁2, hu₂0, hu₂1, hu₂2]
    change 4 ≤ (|a| + |b| + |c|) + (|a - 1| + |b + 1| + |c|) + (|a - 1| + |b| + |c + 1|)
    linarith [le_abs_self a, neg_le_abs (a - 1), neg_le_abs b, le_abs_self (b + 1),
      neg_le_abs c, le_abs_self (c + 1)]
  have hP_ge : (4 / 3 : ℝ) ≤ ‖P‖ := by
    have h0 : ‖u₀‖ ≤ ‖P‖ := by simpa [u₀, he₀, Submodule.norm_coe] using P.le_opNorm e₀
    have h1 : ‖u₁‖ ≤ ‖P‖ := by simpa [u₁, he₁, Submodule.norm_coe] using P.le_opNorm e₁
    have h2 : ‖u₂‖ ≤ ‖P‖ := by simpa [u₂, he₂, Submodule.norm_coe] using P.le_opNorm e₂
    linarith
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hP_ge

/-- **Negative `[Nontrivial]` witness for absolute projection constants (`> 1`).** There exists a
nontrivial real normed space `E` with `1 < NormedSpace.projectionConstant ℝ E`. -/
theorem exists_nontrivial_one_lt_projectionConstant :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Nontrivial E ∧ 1 < NormedSpace.projectionConstant ℝ E := by
  obtain ⟨M, hnt, hlt⟩ := exists_nontrivial_one_lt_relativeProjectionConstant
  exact ⟨M, inferInstance, inferInstance, hnt,
    hlt.trans_le M.relativeProjectionConstant_le_projectionConstant⟩

end Witnesses

end NormedSpace
