module

public import PaperLib.Algebra.Vertex.GradingRestricted
public import Mathlib.Algebra.Module.LinearMap.Star

/-!
# Anti-Linear VOA Involutions and Unitary Vertex Operator Algebras

Foundational definitions, adjoint identities, weight-space orthogonality, CFT-type consequences,
and examples on `(ℂ, 0)` for unitary vertex operator algebras on `TauCeti.FormalVertexAxioms`:

1. **Anti-linear VOA involutions**: `TauCeti.FormalVertexAxioms.AntiLinearInvolution` bundles a
   conjugate-linear order-$2$ automorphism fixing the vacuum $\lvert 0 \rangle$ and conformal
   vector $\omega$ and intertwining all normalized field modes $a_{(n)} b$.
2. **Unitary VOAs (`IsUnitary`)**: Axiomatizes a positive-definite Hermitian sesquilinear form
   $B : V \to_{\mathbb{C}} V \to_{\bar{\mathbb{C}}} \mathbb{C}$ satisfying the Dong--Lin adjoint
   law, and derives Virasoro adjointness $L_r^* = L_{-r}$, self-adjointness of $L_0$, orthogonality
   of distinct weight spaces, vanishing of negative weight spaces, $L_1(V_{(1)}) = 0$, weight-$1$
   primary adjointness, vanishing of locally nilpotent $0$-modes, and normalization
   $w_{(1)} w = \lvert 0 \rangle$.
3. **Examples on $(\mathbb{C}, 0)$**: Unitary structure on $(\mathbb{C}, 0)$ with
   $B(u, v) = u \bar{v}$, and failure of unitarity for $-B$.

## Main declarations

- `TauCeti.FormalVertexAxioms.AntiLinearInvolution`,
  `TauCeti.FormalVertexAxioms.IsUnitary`,
  `TauCeti.FormalVertexAxioms.isUnitary_iff`.
- `TauCeti.FormalVertexAxioms.IsUnitary.virasoroMode_adjoint`,
  `TauCeti.FormalVertexAxioms.IsUnitary.L0_selfAdjoint`,
  `TauCeti.FormalVertexAxioms.IsUnitary.L1_adjoint_Lneg1`,
  `TauCeti.FormalVertexAxioms.IsUnitary.apply_eq_zero_of_ne_weight`,
  `TauCeti.FormalVertexAxioms.IsUnitary.weight_eq_bot_of_neg`,
  `TauCeti.FormalVertexAxioms.IsUnitary.L1_eq_zero_of_weight_one`,
  `TauCeti.FormalVertexAxioms.IsUnitary.weight_one_primary_adjoint`,
  `TauCeti.FormalVertexAxioms.IsUnitary.ncoeff_zero_eq_zero_of_nilpotent`,
  `TauCeti.FormalVertexAxioms.IsUnitary.ncoeff_one_self_eq_vacuum`.
- `TauCeti.FormalVertexAxioms.zeroDerivationComplexInvolution`, `Complex.hermitianForm`,
  `Complex.hermitianForm_apply`, `TauCeti.FormalVertexAxioms.isUnitary_zero_derivation_complex`,
  `TauCeti.FormalVertexAxioms.not_isUnitary_neg_zero_derivation_complex`.

## References

* Masahiko Miyamoto, *Rationality of holomorphic vertex operator algebras*, arXiv:2303.12268
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open VertexOperator
open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Anti-linear VOA involutions and unitary VOAs -/

section AntiLinearInvolution

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An **anti-linear VOA involution** on a complex formal vertex algebra `A` with conformal vector
`ω`: a conjugate-linear involution fixing `A.vacuum` and `ω` and intertwining all modes. -/
structure AntiLinearInvolution (A : FormalVertexAxioms ℂ V) (ω : V) where
  /-- Underlying conjugate-linear endomorphism of `V`. -/
  toLinearMap : V →ₗ⋆[ℂ] V
  /-- `φ` fixes the vacuum vector `A.vacuum`. -/
  map_vacuum' : toLinearMap A.vacuum = A.vacuum
  /-- `φ` fixes the conformal vector `ω`. -/
  map_conformal' : toLinearMap ω = ω
  /-- `φ` intertwines all normalized field modes `a_{(n)} b`. -/
  map_ncoeff' : ∀ (a b : V) (n : ℤ),
    toLinearMap (((A.field a)[[n]]) b) = ((A.field (toLinearMap a))[[n]]) (toLinearMap b)
  /-- `φ` is involutive: `φ (φ v) = v`. -/
  involutive' : ∀ v : V, toLinearMap (toLinearMap v) = v

namespace AntiLinearInvolution

variable {A : FormalVertexAxioms ℂ V} {ω : V}

/-- Coercion of `AntiLinearInvolution` to a function `V → V`. -/
instance instFunLike : FunLike (A.AntiLinearInvolution ω) V V where
  coe φ := φ.toLinearMap
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h

/-- Conjugate-linear map class instance for `AntiLinearInvolution`. -/
instance instSemilinearMapClass :
    SemilinearMapClass (A.AntiLinearInvolution ω) (starRingEnd ℂ) V V where
  map_add φ := φ.toLinearMap.map_add'
  map_smulₛₗ φ := φ.toLinearMap.map_smul'

@[simp, grind =] theorem coe_toLinearMap (φ : A.AntiLinearInvolution ω) : ⇑φ.toLinearMap = φ :=
  by rfl

@[simp, grind =] theorem coe_mk (f : V →ₗ⋆[ℂ] V) (hvac hω hnc hinv) :
    ⇑(⟨f, hvac, hω, hnc, hinv⟩ : A.AntiLinearInvolution ω) = f := by rfl

@[ext] theorem ext {φ ψ : A.AntiLinearInvolution ω} (h : ∀ v : V, φ v = ψ v) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Additivity of an anti-linear VOA involution `φ`. -/
theorem map_add (φ : A.AntiLinearInvolution ω) (u v : V) : φ (u + v) = φ u + φ v :=
  _root_.map_add φ u v

/-- Conjugate-linearity of an anti-linear VOA involution `φ`. -/
theorem map_smul (φ : A.AntiLinearInvolution ω) (c : ℂ) (v : V) : φ (c • v) = star c • φ v :=
  φ.toLinearMap.map_smulₛₗ c v

@[simp, grind =] theorem map_vacuum (φ : A.AntiLinearInvolution ω) : φ A.vacuum = A.vacuum :=
  φ.map_vacuum'

@[simp, grind =] theorem map_conformal (φ : A.AntiLinearInvolution ω) : φ ω = ω :=
  φ.map_conformal'

@[simp, grind =] theorem map_ncoeff (φ : A.AntiLinearInvolution ω) (a b : V) (n : ℤ) :
    φ (((A.field a)[[n]]) b) = ((A.field (φ a))[[n]]) (φ b) := φ.map_ncoeff' a b n

@[simp, grind =] theorem involutive (φ : A.AntiLinearInvolution ω) (v : V) : φ (φ v) = v :=
  φ.involutive' v

/-- Any anti-linear VOA involution `φ` is injective. -/
theorem injective (φ : A.AntiLinearInvolution ω) : Function.Injective φ :=
  Function.Involutive.injective φ.involutive

/-- Any anti-linear VOA involution `φ` is surjective. -/
theorem surjective (φ : A.AntiLinearInvolution ω) : Function.Surjective φ :=
  Function.Involutive.surjective φ.involutive

@[simp, grind =] theorem map_translation (φ : A.AntiLinearInvolution ω) (v : V) :
    φ (A.translation v) = A.translation (φ v) := by
  rw [A.translation_apply, A.translation_apply, φ.map_ncoeff, φ.map_vacuum]

@[simp, grind =] theorem map_virasoroMode (φ : A.AntiLinearInvolution ω) (n : ℤ) (v : V) :
    φ (A.virasoroMode ω n v) = A.virasoroMode ω n (φ v) := by
  rw [A.virasoroMode_apply, A.virasoroMode_apply, φ.map_ncoeff, φ.map_conformal]

/-- An anti-linear VOA involution `φ` preserves every grading-restricted weight space `weight k`.
-/
theorem map_mem_weight {weight : ℤ → Submodule ℂ V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (φ : A.AntiLinearInvolution ω) {k : ℤ} {v : V} (hv : v ∈ weight k) : φ v ∈ weight k := by
  rw [hgr.mem_weight_iff] at hv ⊢; rw [← φ.map_virasoroMode, hv, φ.map_smul, star_intCast]

/-- Membership equivalence `φ v ∈ weight k ↔ v ∈ weight k` for an anti-linear VOA involution. -/
theorem map_mem_weight_iff {weight : ℤ → Submodule ℂ V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (φ : A.AntiLinearInvolution ω) {k : ℤ} {v : V} : φ v ∈ weight k ↔ v ∈ weight k :=
  ⟨fun h ↦ φ.involutive v ▸ φ.map_mem_weight hgr h, φ.map_mem_weight hgr⟩

/-- Iterated mode intertwining for an anti-linear VOA involution `φ`. -/
theorem map_ncoeff_pow (φ : A.AntiLinearInvolution ω) (a v : V) (n : ℤ) (m : ℕ) :
    φ ((((A.field a)[[n]]) ^ m) v) = (((A.field (φ a))[[n]]) ^ m) (φ v) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, φ.map_ncoeff, ih]

@[simp, grind =] theorem map_ncoeff_zero_pow (φ : A.AntiLinearInvolution ω) (a v : V) (m : ℕ) :
    φ ((((A.field a)[[0]]) ^ m) v) = (((A.field (φ a))[[0]]) ^ m) (φ v) :=
  φ.map_ncoeff_pow a v 0 m

end AntiLinearInvolution

/-- A complex formal vertex algebra `(A, ω, weight, φ)` is **unitary** with respect to a
sesquilinear form `B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` if `B` is Hermitian, positive-definite, and satisfies
the Dong--Lin invariance identity. -/
structure IsUnitary (A : FormalVertexAxioms ℂ V) (ω : V) (weight : ℤ → Submodule ℂ V)
    (φ : A.AntiLinearInvolution ω) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop where
  /-- Hermitian symmetry: `star (B u v) = B v u`. -/
  hermitian : ∀ u v : V, star (B u v) = B v u
  /-- Positive-definiteness: `0 < (B v v).re` for all `v ≠ 0`. -/
  posDef : ∀ v : V, v ≠ 0 → 0 < (B v v).re
  /-- Mode-level Dong--Lin invariance identity for homogeneous `a ∈ weight k`. -/
  invariant : ∀ (k : ℤ) ⦃a : V⦄, a ∈ weight k → ∀ (n : ℤ) (u v : V),
    B (∑ᶠ j : ℕ, (((-1 : ℂ) ^ k) / (j.factorial : ℂ)) •
        ((A.field (((A.virasoroMode ω 1) ^ j) a))[[2 * k - n - j - 2]]) u) v =
      B u (((A.field (φ a))[[n]]) v)

/-- Unfolded characterization of `FormalVertexAxioms.IsUnitary`. -/
theorem isUnitary_iff {A : FormalVertexAxioms ℂ V} {ω : V} {weight : ℤ → Submodule ℂ V}
    {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} :
    A.IsUnitary ω weight φ B ↔
      (∀ u v : V, star (B u v) = B v u) ∧ (∀ v : V, v ≠ 0 → 0 < (B v v).re) ∧
      (∀ (k : ℤ) ⦃a : V⦄, a ∈ weight k → ∀ (n : ℤ) (u v : V),
        B (∑ᶠ j : ℕ, (((-1 : ℂ) ^ k) / (j.factorial : ℂ)) •
            ((A.field (((A.virasoroMode ω 1) ^ j) a))[[2 * k - n - j - 2]]) u) v =
          B u (((A.field (φ a))[[n]]) v)) :=
  ⟨fun h ↦ ⟨h.hermitian, h.posDef, h.invariant⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsUnitary

variable {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
  {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}

/-- Self-pairings `B v v` of a Hermitian form are real (`(B v v).im = 0`). -/
theorem im_self_eq_zero (hU : A.IsUnitary ω weight φ B) (v : V) : (B v v).im = 0 := by
  have h := congrArg Complex.im (hU.hermitian v v)
  simp only [Complex.star_def, Complex.conj_im] at h; linarith

/-- Positive-definiteness: `B v v = 0 ↔ v = 0`. -/
theorem self_eq_zero_iff (hU : A.IsUnitary ω weight φ B) {v : V} : B v v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hv; have hpos := hU.posDef v hv; simp [h] at hpos

/-- Positive-semidefiniteness of `Re (B v v)`. -/
theorem self_re_nonneg (hU : A.IsUnitary ω weight φ B) (v : V) : 0 ≤ (B v v).re := by
  rcases eq_or_ne v 0 with rfl | hv; · simp
  exact le_of_lt (hU.posDef v hv)

private lemma invariant_of_L1_eq_zero (hU : A.IsUnitary ω weight φ B) {k : ℤ} {a : V}
    (ha : a ∈ weight k) (hL1 : A.virasoroMode ω 1 a = 0) (n : ℤ) (u v : V) :
    B ((((-1 : ℂ) ^ k) • ((A.field a)[[2 * k - n - 2]]) u)) v =
      B u (((A.field (φ a))[[n]]) v) := by
  have hinv := hU.invariant k ha n u v
  rw [finsum_eq_single _ 0 fun j hj ↦ ?_] at hinv; · simpa using hinv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [pow_succ, mul_apply_eq_comp, hL1, map_zero, map_zero, map_zero, Pi.zero_apply,
    LinearMap.zero_apply, smul_zero]

/-- **Virasoro adjoint law**: `B (L_{-r} u) v = B u (L_r v)` in a unitary grading-restricted VOA. -/
theorem virasoroMode_adjoint (hU : A.IsUnitary ω weight φ B) (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) (r : ℤ) (u v : V) :
    B (A.virasoroMode ω (-r) u) v = B u (A.virasoroMode ω r v) := by
  have hω_mem : ω ∈ weight 2 := by
    rw [hgr.mem_weight_iff, A.virasoroMode_apply, show (0 : ℤ) + 1 = 1 by omega]
    simpa using hω.ncoeff_one_apply_self
  have hω_L1 : A.virasoroMode ω 1 ω = 0 := by
    rw [A.virasoroMode_apply]; exact hω.ncoeff_two_apply_self
  have hinv := hU.invariant_of_L1_eq_zero hω_mem hω_L1 (r + 1) u v
  have hsign : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  rw [hsign, one_smul, φ.map_conformal, show 2 * (2 : ℤ) - (r + 1) - 2 = -r + 1 by omega] at hinv
  simpa [A.virasoroMode_apply] using hinv

/-- Self-adjointness of `L_0`: `B (L_0 u) v = B u (L_0 v)`. -/
theorem L0_selfAdjoint (hU : A.IsUnitary ω weight φ B) (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) (u v : V) :
    B (A.virasoroMode ω 0 u) v = B u (A.virasoroMode ω 0 v) := by
  simpa using hU.virasoroMode_adjoint hω hgr 0 u v

/-- Adjointness between `L_1` and `L_{-1}`: `B (L_1 u) v = B u (L_{-1} v)`. -/
theorem L1_adjoint_Lneg1 (hU : A.IsUnitary ω weight φ B) (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) (u v : V) :
    B (A.virasoroMode ω 1 u) v = B u (A.virasoroMode ω (-1) v) := by
  simpa using hU.virasoroMode_adjoint hω hgr (-1) u v

/-- **Orthogonality of distinct weight spaces**: `B u v = 0` for `u ∈ weight m`, `v ∈ weight n`,
and `m ≠ n`. -/
theorem apply_eq_zero_of_ne_weight (hU : A.IsUnitary ω weight φ B) (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) {m n : ℤ} {u v : V}
    (hu : u ∈ weight m) (hv : v ∈ weight n) (hmn : m ≠ n) : B u v = 0 := by
  have h := hU.L0_selfAdjoint hω hgr u v
  rw [hgr.eigenspace m hu, hgr.eigenspace n hv, map_smul, LinearMap.smul_apply, map_smulₛₗ,
    smul_eq_mul, smul_eq_mul, map_intCast] at h
  exact (mul_eq_zero.mp (by linear_combination h : ((m : ℂ) - (n : ℂ)) * B u v = 0)).resolve_left
    (sub_ne_zero.mpr (Int.cast_injective.ne hmn))

/-- All negative weight subspaces vanish in a unitary grading-restricted VOA. -/
theorem weight_eq_bot_of_neg (hU : A.IsUnitary ω weight φ B) (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) {n : ℤ} (hn : n < 0) :
    weight n = ⊥ := by
  obtain ⟨N, hN⟩ := hgr.lowerTrunc
  have hω_mem : ω ∈ weight 2 := by
    rw [hgr.mem_weight_iff, A.virasoroMode_apply, show (0 : ℤ) + 1 = 1 by omega]
    simpa using hω.ncoeff_one_apply_self
  have hstep : ∀ d : ℕ, ∀ m : ℤ, m < 0 → m < (N : ℤ) + d → weight m = ⊥ := fun d ↦ by
    induction d with
    | zero => intro m _ hm; exact hN m (by omega)
    | succ d ih =>
      intro m hm hmd; rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]
      have hL1_mem : A.virasoroMode ω 1 v ∈ weight (m - 1) := by
        rw [A.virasoroMode_apply]; have hmem := hgr.ncoeff_mem 2 hω_mem hv
        rwa [show (2 : ℤ) + m - 2 - 1 = m - 1 by omega] at hmem
      have hL1 : A.virasoroMode ω 1 v = 0 := by
        rw [ih (m - 1) (by omega) (by omega), Submodule.mem_bot] at hL1_mem; exact hL1_mem
      have hcomm := LinearMap.congr_fun hω.lie_virasoroMode_one_neg_one v
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hL1, map_zero,
        sub_zero, LinearMap.smul_apply, hgr.eigenspace m hv, ← Int.cast_smul_eq_zsmul ℂ,
        smul_smul] at hcomm
      have hB : B (A.virasoroMode ω (-1) v) (A.virasoroMode ω (-1) v) =
          ((2 * m : ℤ) : ℂ) * B v v := by
        rw [hU.virasoroMode_adjoint hω hgr 1 v (A.virasoroMode ω (-1) v), hcomm, map_smulₛₗ,
          smul_eq_mul, map_mul, map_intCast, map_intCast]; push_cast; rfl
      have hre := congrArg Complex.re hB
      have hre_rhs : (((2 * m : ℤ) : ℂ) * B v v).re = (2 * m : ℝ) * (B v v).re := by
        simp [Complex.mul_re]
      rw [hre_rhs] at hre; by_contra hv0
      have hpos := hU.posDef v hv0
      have hnn := hU.self_re_nonneg (A.virasoroMode ω (-1) v)
      have hm_neg : (2 * m : ℝ) < 0 := by exact_mod_cast (by omega : 2 * m < 0)
      nlinarith
  exact hstep ((n - N).toNat + 1) n hn (by omega)

/-- In a unitary CFT-type VOA (`weight 0 = ℂ • |0⟩`), `L_1` annihilates every weight-`1` state. -/
theorem L1_eq_zero_of_weight_one (hU : A.IsUnitary ω weight φ B) (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) (hvac : A.vacuum ≠ 0)
    (hwt0 : weight 0 = Submodule.span ℂ {A.vacuum}) {w : V} (hw : w ∈ weight 1) :
    A.virasoroMode ω 1 w = 0 := by
  have hω_mem : ω ∈ weight 2 := by
    rw [hgr.mem_weight_iff, A.virasoroMode_apply, show (0 : ℤ) + 1 = 1 by omega]
    simpa using hω.ncoeff_one_apply_self
  have hmem : A.virasoroMode ω 1 w ∈ weight 0 := by
    rw [A.virasoroMode_apply]; have hm := hgr.ncoeff_mem 2 hω_mem hw
    rwa [show (2 : ℤ) + 1 - 2 - 1 = 0 by omega] at hm
  rw [hwt0, Submodule.mem_span_singleton] at hmem; obtain ⟨r, hr⟩ := hmem
  have hB : B (A.virasoroMode ω 1 w) A.vacuum = 0 := by
    rw [hU.L1_adjoint_Lneg1 hω hgr, hω.virasoroMode_neg_one_eq_translation,
      A.translation_vacuum, map_zero]
  rw [← hr, map_smul, LinearMap.smul_apply, smul_eq_mul] at hB
  rw [← hr, (mul_eq_zero.mp hB).resolve_right (hU.self_eq_zero_iff.not.mpr hvac), zero_smul]

/-- **Weight-$1$ primary adjoint law**: `B (w_{(-n)} u) v = -B u ((φ w)_{(n)} v)`. -/
theorem weight_one_primary_adjoint (hU : A.IsUnitary ω weight φ B) {w : V} (hw : w ∈ weight 1)
    (hL1 : A.virasoroMode ω 1 w = 0) (n : ℤ) (u v : V) :
    B (((A.field w)[[-n]]) u) v = -B u (((A.field (φ w))[[n]]) v) := by
  have hinv := hU.invariant_of_L1_eq_zero hw hL1 n u v
  rw [zpow_one, neg_one_smul, map_neg, LinearMap.neg_apply,
    show 2 * (1 : ℤ) - n - 2 = -n by omega] at hinv
  exact neg_eq_iff_eq_neg.mp hinv

/-- **Vanishing of nilpotent $0$-modes**: a locally nilpotent `w_{(0)}` with `w ∈ weight 1`,
`L_1 w = 0`, and `φ w = ±w` vanishes identically. -/
theorem ncoeff_zero_eq_zero_of_nilpotent (hU : A.IsUnitary ω weight φ B) {w : V} (hw : w ∈ weight 1)
    (hL1 : A.virasoroMode ω 1 w = 0) (hφw : φ w = -w ∨ φ w = w)
    (hnilp : ∀ v : V, ∃ m : ℕ, (((A.field w)[[0]]) ^ m) v = 0) : (A.field w)[[0]] = 0 := by
  have hadj : (∀ u v : V, B (((A.field w)[[0]]) u) v = B u (((A.field w)[[0]]) v)) ∨
      (∀ u v : V, B (((A.field w)[[0]]) u) v = -B u (((A.field w)[[0]]) v)) := by
    rcases hφw with hneg | hpos
    · left; intro u v; have h := hU.weight_one_primary_adjoint hw hL1 0 u v
      rwa [neg_zero, hneg, map_neg, map_neg, Pi.neg_apply, LinearMap.neg_apply, map_neg,
        neg_neg] at h
    · right; intro u v
      have h := hU.weight_one_primary_adjoint hw hL1 0 u v; rwa [neg_zero, hpos] at h
  have hstep : ∀ (m : ℕ) (v : V), (((A.field w)[[0]]) ^ m) v = 0 → ((A.field w)[[0]]) v = 0 := by
    intro m; induction m with
    | zero => intro v hv; simp at hv; simp [hv]
    | succ m ih =>
      rcases m with _ | m; · intro v hv; simpa using hv
      intro v hv; apply ih v; rw [← hU.self_eq_zero_iff]
      have hpow : (((A.field w)[[0]]) ^ (m + 1)) v =
          ((A.field w)[[0]]) ((((A.field w)[[0]]) ^ m) v) := by rw [pow_succ', mul_apply_eq_comp]
      have hpow2 : ((A.field w)[[0]]) (((A.field w)[[0]]) ((((A.field w)[[0]]) ^ m) v)) = 0 := by
        rw [← hpow, ← mul_apply_eq_comp, ← pow_succ']; exact hv
      rcases hadj with hsym | hskew
      · rw [hpow, hsym, hpow2, map_zero]
      · rw [hpow, hskew, hpow2, map_zero, neg_zero]
  ext v; obtain ⟨m, hm⟩ := hnilp v; exact hstep m v hm

/-- **Normalization of weight-$1$ self-pairing**: `w_{(1)} w = |0⟩` when `φ w = -w` and
`B w w = B |0⟩ |0⟩` in a unitary CFT-type VOA. -/
theorem ncoeff_one_self_eq_vacuum (hU : A.IsUnitary ω weight φ B) (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) (hvac : A.vacuum ≠ 0)
    (hwt0 : weight 0 = Submodule.span ℂ {A.vacuum}) {w : V} (hw : w ∈ weight 1) (hφw : φ w = -w)
    (hnorm : B w w = B A.vacuum A.vacuum) : ((A.field w)[[1]]) w = A.vacuum := by
  have hL1 := hU.L1_eq_zero_of_weight_one hω hgr hvac hwt0 hw
  have hmem : ((A.field w)[[1]]) w ∈ weight 0 := by
    have hm := hgr.ncoeff_mem 1 hw hw; rwa [show (1 : ℤ) + 1 - 1 - 1 = 0 by omega] at hm
  rw [hwt0, Submodule.mem_span_singleton] at hmem; obtain ⟨r, hr⟩ := hmem
  have hB : B (((A.field w)[[1]]) w) A.vacuum = B A.vacuum A.vacuum := by
    have hadj := hU.weight_one_primary_adjoint hw hL1 (-1) w A.vacuum
    rwa [neg_neg, hφw, map_neg, map_neg, Pi.neg_apply, LinearMap.neg_apply,
      A.ncoeff_neg_one_field_apply_vacuum, map_neg, neg_neg, hnorm] at hadj
  rw [← hr, map_smul, LinearMap.smul_apply, smul_eq_mul] at hB
  have hr1 : r = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination hB : (r - 1) * B A.vacuum A.vacuum = 0)).resolve_right
      (hU.self_eq_zero_iff.not.mpr hvac))
  rw [← hr, hr1, one_smul]

end IsUnitary

end AntiLinearInvolution

/-! ### 2. Examples on `(ℂ, 0)` -/

section UnitaryWitnesses

private lemma ncoeff_zero_derivation_complex_of_ne (c : ℂ) {m : ℤ} (hm : m ≠ -1) :
    (((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms.field c)[[m]]) = 0 := by
  rcases le_or_gt 0 m with hnn | hneg
  · exact Derivation.ncoeff_formalVertexAxioms_field_of_nonneg (0 : Derivation ℂ ℂ ℂ) c hnn
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -(j + 1 : ℕ) - 1 := ⟨(-m - 2).toNat, by omega⟩
    rw [Derivation.ncoeff_formalVertexAxioms_field_neg (0 : Derivation ℂ ℂ ℂ) c (j + 1)]
    simp [pow_succ]

/-- Conjugation as an anti-linear VOA involution on `(ℂ, 0)` with `ω = 0`. -/
def zeroDerivationComplexInvolution :
    ((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms).AntiLinearInvolution 0 where
  toLinearMap :=
    { toFun := starRingEnd ℂ
      map_add' := map_add _
      map_smul' := fun _ _ ↦ by simp }
  map_vacuum' := by
    rw [Derivation.formalVertexAxioms_vacuum]; exact map_one (starRingEnd ℂ)
  map_conformal' := map_zero (starRingEnd ℂ)
  map_ncoeff' a b n := by
    rcases eq_or_ne n (-1) with rfl | hn
    · change (starRingEnd ℂ) ((((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms.field a)[[-1]]) b) =
        (((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms.field ((starRingEnd ℂ) a))[[-1]])
          ((starRingEnd ℂ) b)
      rw [Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply,
        Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply]
      exact map_mul (starRingEnd ℂ) a b
    · rw [ncoeff_zero_derivation_complex_of_ne a hn,
        ncoeff_zero_derivation_complex_of_ne _ hn, LinearMap.zero_apply, LinearMap.zero_apply]
      exact map_zero (starRingEnd ℂ)
  involutive' v := Complex.conj_conj v

private lemma zeroDerivationComplexInvolution_def (v : ℂ) :
    zeroDerivationComplexInvolution v = starRingEnd ℂ v := by rfl

end UnitaryWitnesses

end TauCeti.FormalVertexAxioms

namespace Complex

/-- Standard positive-definite Hermitian form `(u, v) ↦ u * star v` on `ℂ`. -/
def hermitianForm : ℂ →ₗ[ℂ] ℂ →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := fun v ↦ u * star v
      map_add' := fun x y ↦ by rw [star_add, mul_add]
      map_smul' := fun r x ↦ by simp only [smul_eq_mul, star_mul', Complex.star_def]; ring }
  map_add' x y := LinearMap.ext fun _ ↦ by simp [add_mul]
  map_smul' r x := LinearMap.ext fun _ ↦ by simp [mul_assoc]

/-- Evaluation of `Complex.hermitianForm`: `Complex.hermitianForm u v = u * star v`. -/
@[simp, grind =] theorem hermitianForm_apply (u v : ℂ) :
    hermitianForm u v = u * star v := by rfl

end Complex

namespace TauCeti.FormalVertexAxioms

section UnitaryWitnesses

/-- On the complex vertex algebra `(ℂ, 0)`, the conformal vector `ω = 0`, conjugation `φ`,
and Hermitian form `B u v = u * star v` satisfy `IsUnitary`. -/
theorem isUnitary_zero_derivation_complex :
    ((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms).IsUnitary 0
      (fun n : ℤ ↦ if n = 0 then ⊤ else ⊥)
      zeroDerivationComplexInvolution Complex.hermitianForm := by
  refine ⟨fun u v ↦ ?_, fun v hv ↦ ?_, fun k a ha n u v ↦ ?_⟩
  · simp [mul_comm]
  · simp only [Complex.hermitianForm_apply, Complex.star_def, Complex.mul_conj]
    have hpos : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv
    exact_mod_cast hpos
  · rcases eq_or_ne k 0 with rfl | hk
    · have hL1 : ∀ j : ℕ, 1 ≤ j →
          ((((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms).virasoroMode 0 1) ^ j) a = 0 :=
        fun j hj ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          rw [pow_succ, mul_apply_eq_comp, virasoroMode_zero_left, LinearMap.zero_apply, map_zero]
      rw [finsum_eq_single _ 0 fun j hj ↦ by rw [hL1 j (Nat.pos_of_ne_zero hj)]; simp]
      simp only [zpow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_apply_eq_self,
        one_smul, mul_zero, zero_sub, Nat.cast_zero, sub_zero]
      rcases eq_or_ne n (-1) with rfl | hn
      · rw [show -(-1 : ℤ) - 2 = -1 by omega,
          Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply,
          Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply]
        simp [zeroDerivationComplexInvolution_def, mul_assoc, mul_comm, mul_left_comm]
      · rw [ncoeff_zero_derivation_complex_of_ne a (by omega),
          ncoeff_zero_derivation_complex_of_ne _ hn]; simp
    · have ha0 : a = 0 := by simpa [hk] using ha
      subst ha0; simp [finsum_zero]

/-- Negating `Complex.hermitianForm` fails `IsUnitary` on `(ℂ, 0)` because positive-definiteness
fails at `1 ≠ 0`. -/
theorem not_isUnitary_neg_zero_derivation_complex :
    ¬ ((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms).IsUnitary 0
      (fun n : ℤ ↦ if n = 0 then ⊤ else ⊥)
      zeroDerivationComplexInvolution (-Complex.hermitianForm) := by
  intro hU
  have hpos := hU.posDef 1 one_ne_zero
  simp only [LinearMap.neg_apply, Complex.hermitianForm_apply, star_one, mul_one,
    Complex.neg_re, Complex.one_re] at hpos
  linarith

end UnitaryWitnesses

end TauCeti.FormalVertexAxioms
