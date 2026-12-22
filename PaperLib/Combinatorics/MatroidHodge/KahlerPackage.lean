module

public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The Abstract Kähler Package and Hodge–Riemann Log-Concavity on Graded Algebras

Formulates Poincaré duality, Hard Lefschetz, signed Hodge–Riemann bilinear relations, and the
Kähler package on commutative internally `ℕ`-graded algebras `A = ⨁ k, 𝒜 k` of formal top degree
`d : ℕ` over fields and linearly ordered fields, establishing symmetric Betti unimodality,
orthogonal primitive splittings, degree-`1` strict Lorentzian inertia, Lorentzian reverse
Cauchy–Schwarz, Khovanskii–Teissier mixed-intersection log-concavity, and truncated-polynomial
models.

## Main declarations

- `GradedAlgebra.poincarePairing`, `GradedAlgebra.SatisfiesPoincareDuality`,
  `GradedAlgebra.poincareDualEquiv`, `GradedAlgebra.poincareEquiv`: Poincaré intersection pairing,
  Poincaré duality predicate, and linear equivalences.
- `GradedAlgebra.lefschetzMap`, `GradedAlgebra.kahlerPrimitive`,
  `GradedAlgebra.SatisfiesHardLefschetz`, `GradedAlgebra.hardLefschetzEquiv`: Lefschetz reflection
  maps, primitive subspaces `P_ℓ^k`, and Hard Lefschetz predicate.
- `GradedAlgebra.lefschetzBilin`, `GradedAlgebra.SatisfiesHodgeRiemann`,
  `GradedAlgebra.SatisfiesKahlerPackage`: Lefschetz bilinear forms `Q_{ℓ, k}`, signed Hodge–Riemann
  relations, and the Kähler package.
- `GradedAlgebra.finrank_eq_finrank_sub_of_satisfiesPoincareDuality`,
  `GradedAlgebra.isModeOfFin_half_finrank_of_satisfiesHardLefschetz`,
  `GradedAlgebra.isUnimodalFin_finrank_of_satisfiesHardLefschetz`,
  `GradedAlgebra.isUnimodalFin_rank_of_satisfiesHardLefschetz`,
  `GradedAlgebra.isCompl_map_mul_kahlerPrimitive`,
  `GradedAlgebra.lefschetzBilin_mul_eq_zero_of_mem_kahlerPrimitive`: Poincaré symmetry,
  centered-mode Betti unimodality, and `Q_{ℓ, k}`-orthogonal primitive decomposition.
- `GradedAlgebra.deg_pow_pos_of_satisfiesKahlerPackage`,
  `GradedAlgebra.isCompl_span_kahlerPrimitive_one`,
  `GradedAlgebra.sigPos_lefschetzBilin_one_eq_one`,
  `GradedAlgebra.sigNeg_lefschetzBilin_one_add_one_eq_finrank`,
  `GradedAlgebra.sigNeg_lefschetzBilin_one_add_one_eq_card`: strict positivity `deg(ℓ^d) > 0` and
  degree-`1` strict Lorentzian signature.
- `LinearMap.BilinForm.mul_self_le_sq_of_sigPos_le_one`,
  `GradedAlgebra.deg_pow_sub_two_mul_le_sq`, `GradedAlgebra.mixedIntersection_logConcave`:
  Lorentzian reverse Cauchy–Schwarz and Khovanskii–Teissier mixed-intersection log-concavity.
- `GradedAlgebra.truncPolyPiece`, `GradedAlgebra.truncPolyGradedAlgebra`,
  `GradedAlgebra.truncPolyDeg`, `GradedAlgebra.truncPolyClass`,
  `GradedAlgebra.satisfiesKahlerPackage_truncPoly`,
  `GradedAlgebra.not_satisfiesHodgeRiemann_neg_truncPoly_two`: truncated univariate polynomial
  Kähler models `K[X] ⧸ Ideal.span {X ^ (d + 1)}` and non-Kähler orientation separation.
-/

@[expose] public section

open scoped DirectSum Polynomial

/-! ### 1. General Lorentzian Reverse Cauchy–Schwarz Inequality -/

namespace LinearMap.BilinForm

section LorentzianCauchySchwarz
variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Lorentzian Reverse Cauchy–Schwarz Inequality**: for any symmetric bilinear form `B` on a
finite-dimensional vector space `V` over a linearly ordered field `K` with
`sigPos B.toQuadraticMap ≤ 1`, every `x, y : V` with `0 ≤ B x x` satisfies
`B x x * B y y ≤ (B x y) ^ 2`. -/
theorem mul_self_le_sq_of_sigPos_le_one (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hsig : sigPos B.toQuadraticMap ≤ 1) {x y : V} (hx : 0 ≤ B x x) :
    B x x * B y y ≤ (B x y) ^ 2 := by
  rcases eq_or_lt_of_le hx with hx0 | hxp
  · rw [← hx0, zero_mul]; exact sq_nonneg (B x y)
  · have h_ortho : ∀ z ∈ B.orthogonal (Submodule.span K {x}), B z z ≤ 0 := fun z hz ↦ by
      by_contra hlt; have hzp : 0 < B z z := not_le.mp hlt
      have hzx : B x z = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hz) x (Submodule.mem_span_singleton_self x)
      have hv_ortho : B.iIsOrtho ![x, z] := by
        rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hzx
        · exact (hB.eq z x).trans hzx
        · exact absurd rfl hij
      have hcard := B.card_le_sigPos_toQuadraticMap_of_iIsOrtho hv_ortho
        (fun i ↦ by fin_cases i <;> [exact hxp; exact hzp])
      rw [Fintype.card_fin] at hcard; omega
    let z : V := B x x • y - B x y • x
    have hz_nonpos : B z z ≤ 0 := h_ortho z <| LinearMap.BilinForm.mem_orthogonal_iff.mpr
      fun w hw ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        simp only [z, map_smul, map_sub, LinearMap.smul_apply, smul_eq_mul]; ring
    have hz_eval : B z z = B x x * (B x x * B y y - (B x y) ^ 2) := by
      simp only [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hB.eq y x]; ring
    linarith [nonpos_of_mul_nonpos_right (hz_eval ▸ hz_nonpos) hxp]

end LorentzianCauchySchwarz
end LinearMap.BilinForm
/-! ### 2. Poincaré Duality, Hard Lefschetz, Hodge–Riemann, and the Kähler Package -/
namespace GradedAlgebra
section PrimitiveSubmodule
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] (𝒜 : ℕ → Submodule K A) (d : ℕ)

/-- The `k`-th primitive subspace $P_\ell^k = \{x \in A^k \mid \ell^{d - 2 k + 1} x = 0\}$
inside `𝒜 k`. -/
noncomputable def kahlerPrimitive (ℓ : A) (k : ℕ) : Submodule K (𝒜 k) :=
  LinearMap.ker ((LinearMap.mulLeft K (ℓ ^ (d - 2 * k + 1))).comp (𝒜 k).subtype)

/-- Definitional equation for `GradedAlgebra.kahlerPrimitive`. -/
lemma kahlerPrimitive_def (ℓ : A) (k : ℕ) :
    kahlerPrimitive 𝒜 d ℓ k =
      LinearMap.ker ((LinearMap.mulLeft K (ℓ ^ (d - 2 * k + 1))).comp (𝒜 k).subtype) := rfl

/-- Membership in `kahlerPrimitive 𝒜 d ℓ k` is annihilation by $\ell^{d - 2 k + 1}$. -/
@[simp, grind =] lemma mem_kahlerPrimitive_iff {ℓ : A} {k : ℕ} {x : 𝒜 k} :
    x ∈ kahlerPrimitive 𝒜 d ℓ k ↔ ℓ ^ (d - 2 * k + 1) * x.val = 0 := Iff.rfl
end PrimitiveSubmodule

section Definitions
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A) [SetLike.GradedMonoid 𝒜] (d : ℕ)

/-- Power of `ℓ ∈ 𝒜 1` belongs to `𝒜 n`. -/
lemma pow_mem_of_mem_one {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) (n : ℕ) : ℓ ^ n ∈ 𝒜 n := by
  have h := SetLike.pow_mem_graded n hℓ; rwa [smul_eq_mul, mul_one] at h

/-- Homogeneous product membership `x * y ∈ 𝒜 d` when `x ∈ 𝒜 k`, `y ∈ 𝒜 (d - k)`, and `k ≤ d`. -/
lemma mul_mem_top_of_le {k : ℕ} (hk : k ≤ d) {x y : A} (hx : x ∈ 𝒜 k) (hy : y ∈ 𝒜 (d - k)) :
    x * y ∈ 𝒜 d := by
  have h := SetLike.GradedMul.mul_mem hx hy; rwa [Nat.add_sub_of_le hk] at h

/-- Homogeneous power-product membership `ℓ ^ (d - 2 * k) * x ∈ 𝒜 (d - k)` for `2 * k ≤ d`. -/
lemma pow_sub_two_mul_mem {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) {k : ℕ} (hk : 2 * k ≤ d) {x : A}
    (hx : x ∈ 𝒜 k) : ℓ ^ (d - 2 * k) * x ∈ 𝒜 (d - k) := by
  have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (d - 2 * k)) hx
  rwa [show d - 2 * k + k = d - k by omega] at h

/-- Homogeneous triple product membership `ℓ ^ (d - 2 * k) * (x * y) ∈ 𝒜 d` for `2 * k ≤ d`. -/
lemma pow_sub_two_mul_mul_mem_top {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) {k : ℕ} (hk : 2 * k ≤ d) {x y : A}
    (hx : x ∈ 𝒜 k) (hy : y ∈ 𝒜 k) : ℓ ^ (d - 2 * k) * (x * y) ∈ 𝒜 d := by
  have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (d - 2 * k))
    (SetLike.GradedMul.mul_mem hx hy)
  rwa [show d - 2 * k + (k + k) = d by omega] at h

/-- The Poincaré intersection pairing $\langle x, y \rangle_k = \mathrm{deg}(x y)$ for `k ≤ d`. -/
noncomputable def poincarePairing (deg : 𝒜 d →ₗ[K] K) (k : ℕ) (hk : k ≤ d) :
    𝒜 k →ₗ[K] 𝒜 (d - k) →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y ↦ deg ⟨x.val * y.val, mul_mem_top_of_le 𝒜 d hk x.property y.property⟩)
    (fun x₁ x₂ y ↦ by rw [← map_add]; congr 1; ext; exact add_mul x₁.val x₂.val y.val)
    (fun c x y ↦ by rw [← map_smul]; congr 1; ext; exact smul_mul_assoc c x.val y.val)
    (fun x y₁ y₂ ↦ by rw [← map_add]; congr 1; ext; exact mul_add x.val y₁.val y₂.val)
    (fun c x y ↦ by rw [← map_smul]; congr 1; ext; exact mul_smul_comm c x.val y.val)

/-- Evaluation equation for `GradedAlgebra.poincarePairing`. -/
@[simp, grind =]
lemma poincarePairing_apply (deg : 𝒜 d →ₗ[K] K) (k : ℕ) (hk : k ≤ d) (x : 𝒜 k) (y : 𝒜 (d - k)) :
    poincarePairing 𝒜 d deg k hk x y =
        deg ⟨x.val * y.val, mul_mem_top_of_le 𝒜 d hk x.property y.property⟩ := rfl

/-- `(A, d, deg)` satisfies **Poincaré duality** if `poincarePairing` is bijective for `k ≤ d`. -/
def SatisfiesPoincareDuality (deg : 𝒜 d →ₗ[K] K) : Prop :=
  ∀ (k : ℕ) (hk : k ≤ d), Function.Bijective (poincarePairing 𝒜 d deg k hk)

/-- Definitional equation for `GradedAlgebra.SatisfiesPoincareDuality`. -/
lemma satisfiesPoincareDuality_def (deg : 𝒜 d →ₗ[K] K) :
    SatisfiesPoincareDuality 𝒜 d deg =
      ∀ (k : ℕ) (hk : k ≤ d), Function.Bijective (poincarePairing 𝒜 d deg k hk) := rfl

/-- Characterization of `GradedAlgebra.SatisfiesPoincareDuality` by bijectivity of
`poincarePairing` in every degree `k ≤ d`. -/
@[simp, grind =] lemma satisfiesPoincareDuality_iff {deg : 𝒜 d →ₗ[K] K} :
    SatisfiesPoincareDuality 𝒜 d deg ↔
      ∀ (k : ℕ) (hk : k ≤ d), Function.Bijective (poincarePairing 𝒜 d deg k hk) := Iff.rfl

/-- Under Poincaré duality, `poincarePairing` induces `𝒜 k ≃ₗ[K] Module.Dual K (𝒜 (d - k))`. -/
noncomputable def poincareDualEquiv {deg : 𝒜 d →ₗ[K] K}
    (hPD : SatisfiesPoincareDuality 𝒜 d deg) (k : ℕ) (hk : k ≤ d) :
    𝒜 k ≃ₗ[K] Module.Dual K (𝒜 (d - k)) :=
  LinearEquiv.ofBijective (poincarePairing 𝒜 d deg k hk) (hPD k hk)

/-- Evaluation equation for `GradedAlgebra.poincareDualEquiv`. -/
@[simp] lemma poincareDualEquiv_apply {deg : 𝒜 d →ₗ[K] K}
    (hPD : SatisfiesPoincareDuality 𝒜 d deg) (k : ℕ) (hk : k ≤ d) (x : 𝒜 k) (y : 𝒜 (d - k)) :
    poincareDualEquiv 𝒜 d hPD k hk x y =
        deg ⟨x.val * y.val, mul_mem_top_of_le 𝒜 d hk x.property y.property⟩ := rfl

/-- Single-step multiplication map `x ↦ ℓ * x` from `𝒜 k` to `𝒜 (k + 1)` for `ℓ ∈ 𝒜 1`. -/
noncomputable def lefschetzStepMap {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) (k : ℕ) : 𝒜 k →ₗ[K] 𝒜 (k + 1) where
  toFun x := ⟨ℓ * x.val, Nat.add_comm 1 k ▸ SetLike.GradedMul.mul_mem hℓ x.property⟩
  map_add' x₁ x₂ := by ext; exact mul_add ℓ x₁.val x₂.val
  map_smul' c x := by ext; exact mul_smul_comm c ℓ x.val

/-- Coercion evaluation equation for `GradedAlgebra.lefschetzStepMap`. -/
@[simp, grind =] lemma coe_lefschetzStepMap_apply {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) (k : ℕ) (x : 𝒜 k) :
    (lefschetzStepMap 𝒜 hℓ k x : A) = ℓ * x.val := rfl

/-- Lefschetz reflection map $L_\ell^{(k)} : A^k \to A^{d - k}$, $x \mapsto \ell^{d - 2 k} x$. -/
noncomputable def lefschetzMap {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) (k : ℕ) (hk : 2 * k ≤ d) :
    𝒜 k →ₗ[K] 𝒜 (d - k) where
  toFun x := ⟨ℓ ^ (d - 2 * k) * x.val, pow_sub_two_mul_mem 𝒜 d hℓ hk x.property⟩
  map_add' x₁ x₂ := by ext; exact mul_add _ x₁.val x₂.val
  map_smul' c x := by ext; exact mul_smul_comm c _ x.val

/-- Coercion evaluation equation for `GradedAlgebra.lefschetzMap`. -/
@[simp, grind =]
lemma coe_lefschetzMap_apply {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) (k : ℕ) (hk : 2 * k ≤ d) (x : 𝒜 k) :
    (lefschetzMap 𝒜 d hℓ k hk x : A) = ℓ ^ (d - 2 * k) * x.val := rfl

/-- `ℓ ∈ 𝒜 1` satisfies **Hard Lefschetz** if `lefschetzMap` is bijective for all `2 * k ≤ d`. -/
def SatisfiesHardLefschetz {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) : Prop :=
  ∀ (k : ℕ) (hk : 2 * k ≤ d), Function.Bijective (lefschetzMap 𝒜 d hℓ k hk)

/-- Definitional equation for `GradedAlgebra.SatisfiesHardLefschetz`. -/
lemma satisfiesHardLefschetz_def {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) :
    SatisfiesHardLefschetz 𝒜 d hℓ =
      ∀ (k : ℕ) (hk : 2 * k ≤ d), Function.Bijective (lefschetzMap 𝒜 d hℓ k hk) := rfl

/-- Characterization of `GradedAlgebra.SatisfiesHardLefschetz` by bijectivity of
`lefschetzMap` for all `2 * k ≤ d`. -/
@[simp, grind =] lemma satisfiesHardLefschetz_iff {ℓ : A} {hℓ : ℓ ∈ 𝒜 1} :
    SatisfiesHardLefschetz 𝒜 d hℓ ↔
      ∀ (k : ℕ) (hk : 2 * k ≤ d), Function.Bijective (lefschetzMap 𝒜 d hℓ k hk) := Iff.rfl

/-- Under Hard Lefschetz, `lefschetzMap` upgrades to `𝒜 k ≃ₗ[K] 𝒜 (d - k)` for `2 * k ≤ d`. -/
noncomputable def hardLefschetzEquiv {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) (k : ℕ) (hk : 2 * k ≤ d) : 𝒜 k ≃ₗ[K] 𝒜 (d - k) :=
  LinearEquiv.ofBijective (lefschetzMap 𝒜 d hℓ k hk) (hHL k hk)

/-- Coercion evaluation equation for `GradedAlgebra.hardLefschetzEquiv`. -/
@[simp] lemma coe_hardLefschetzEquiv_apply {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) (k : ℕ) (hk : 2 * k ≤ d) (x : 𝒜 k) :
    (hardLefschetzEquiv 𝒜 d hHL k hk x : A) = ℓ ^ (d - 2 * k) * x.val := rfl

/-- The `k`-th Lefschetz symmetric bilinear form
$Q_{\ell, k}(x, y) = \mathrm{deg}(\ell^{d - 2 k} x y)$. -/
noncomputable def lefschetzBilin (deg : 𝒜 d →ₗ[K] K) {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) (k : ℕ)
    (hk : 2 * k ≤ d) : LinearMap.BilinForm K (𝒜 k) :=
  LinearMap.mk₂ K
    (fun x y ↦ deg ⟨ℓ ^ (d - 2 * k) * (x.val * y.val),
      pow_sub_two_mul_mul_mem_top 𝒜 d hℓ hk x.property y.property⟩)
    (fun x₁ x₂ y ↦ by
      rw [← map_add]; congr 1; apply Subtype.ext; simp only [Submodule.coe_add]; ring)
    (fun c x y ↦ by
      rw [← map_smul]; congr 1; apply Subtype.ext
      change ℓ ^ (d - 2 * k) * ((c • x.val) * y.val) = c • (ℓ ^ (d - 2 * k) * (x.val * y.val))
      rw [smul_mul_assoc, mul_smul_comm])
    (fun x y₁ y₂ ↦ by
      rw [← map_add]; congr 1; apply Subtype.ext; simp only [Submodule.coe_add]; ring)
    (fun c x y ↦ by
      rw [← map_smul]; congr 1; apply Subtype.ext
      change ℓ ^ (d - 2 * k) * (x.val * (c • y.val)) = c • (ℓ ^ (d - 2 * k) * (x.val * y.val))
      rw [mul_smul_comm, mul_smul_comm])

/-- Evaluation equation for `GradedAlgebra.lefschetzBilin`. -/
@[simp, grind =]
lemma lefschetzBilin_apply (deg : 𝒜 d →ₗ[K] K) {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) (k : ℕ) (hk : 2 * k ≤ d)
    (x y : 𝒜 k) :
    lefschetzBilin 𝒜 d deg hℓ k hk x y =
      deg ⟨ℓ ^ (d - 2 * k) *
          (x.val * y.val), pow_sub_two_mul_mul_mem_top 𝒜 d hℓ hk x.property y.property⟩ := rfl

/-- `lefschetzBilin` is a symmetric bilinear form on `𝒜 k`. -/
theorem isSymm_lefschetzBilin (deg : 𝒜 d →ₗ[K] K) {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) (k : ℕ)
    (hk : 2 * k ≤ d) : (lefschetzBilin 𝒜 d deg hℓ k hk).IsSymm :=
  ⟨fun x y ↦ by simp only [lefschetzBilin_apply, mul_comm x.val y.val]⟩

/-- Homogeneous membership helper for mixed-weight bilinear forms on `𝒜 1`. -/
lemma mixed_mul_mem_top {α β : A} (hα : α ∈ 𝒜 1) (hβ : β ∈ 𝒜 1) {k : ℕ} (hk : k + 2 ≤ d)
    {u v : A} (hu : u ∈ 𝒜 1) (hv : v ∈ 𝒜 1) : α ^ (d - 2 - k) * β ^ k * (u * v) ∈ 𝒜 d := by
  have h := SetLike.GradedMul.mul_mem
    (SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hα (d - 2 - k)) (pow_mem_of_mem_one 𝒜 hβ k))
    (SetLike.GradedMul.mul_mem hu hv)
  rwa [show d - 2 - k + k + (1 + 1) = d by omega] at h

/-- Mixed-weight symmetric bilinear form $B_{\alpha, \beta, k}(u, v) =
\mathrm{deg}(\alpha^{d - 2 - k} \beta^k u v)$ on `𝒜 1` for `k + 2 ≤ d`. -/
noncomputable def mixedWeightBilin (deg : 𝒜 d →ₗ[K] K) {α β : A} (hα : α ∈ 𝒜 1) (hβ : β ∈ 𝒜 1)
    (k : ℕ) (hk : k + 2 ≤ d) : LinearMap.BilinForm K (𝒜 1) :=
  LinearMap.mk₂ K
    (fun u v ↦ deg ⟨α ^ (d - 2 - k) * β ^ k * (u.val * v.val),
      mixed_mul_mem_top 𝒜 d hα hβ hk u.property v.property⟩)
    (fun u₁ u₂ v ↦ by
      rw [← map_add]; congr 1; apply Subtype.ext; simp only [Submodule.coe_add]; ring)
    (fun c u v ↦ by
      rw [← map_smul]; congr 1; apply Subtype.ext
      change α ^ (d - 2 - k) * β ^ k * ((c • u.val) * v.val) =
        c • (α ^ (d - 2 - k) * β ^ k * (u.val * v.val))
      rw [smul_mul_assoc, mul_smul_comm])
    (fun u v₁ v₂ ↦ by
      rw [← map_add]; congr 1; apply Subtype.ext; simp only [Submodule.coe_add]; ring)
    (fun c u v ↦ by
      rw [← map_smul]; congr 1; apply Subtype.ext
      change α ^ (d - 2 - k) * β ^ k * (u.val * (c • v.val)) =
        c • (α ^ (d - 2 - k) * β ^ k * (u.val * v.val))
      rw [mul_smul_comm, mul_smul_comm])

/-- Evaluation equation for `GradedAlgebra.mixedWeightBilin`. -/
@[simp, grind =] lemma mixedWeightBilin_apply (deg : 𝒜 d →ₗ[K] K) {α β : A} (hα : α ∈ 𝒜 1)
    (hβ : β ∈ 𝒜 1) (k : ℕ) (hk : k + 2 ≤ d) (u v : 𝒜 1) :
    mixedWeightBilin 𝒜 d deg hα hβ k hk u v =
      deg ⟨α ^ (d - 2 -
          k) * β ^ k * (u.val * v.val), mixed_mul_mem_top 𝒜 d hα hβ hk u.property v.property⟩ := rfl

/-- Homogeneous membership helper `α ^ (d - k) * β ^ k ∈ 𝒜 d` for `α, β ∈ 𝒜 1` and `k ≤ d`. -/
lemma mixed_pow_mul_mem_top {α β : A} (hα : α ∈ 𝒜 1) (hβ : β ∈ 𝒜 1) {k : ℕ} (hk : k ≤ d) :
    α ^ (d - k) * β ^ k ∈ 𝒜 d := by
  have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hα (d - k)) (pow_mem_of_mem_one 𝒜 hβ k)
  rwa [Nat.sub_add_cancel hk] at h

/-- The `k`-th mixed intersection number $m_k = \mathrm{deg}(\alpha^{d - k} \beta^k)$. -/
noncomputable def mixedIntersection (deg : 𝒜 d →ₗ[K] K) {α β : A} (hα : α ∈ 𝒜 1) (hβ : β ∈ 𝒜 1)
    (k : ℕ) (hk : k ≤ d) : K :=
  deg ⟨α ^ (d - k) * β ^ k, mixed_pow_mul_mem_top 𝒜 d hα hβ hk⟩

/-- Evaluation equation for `GradedAlgebra.mixedIntersection`. -/
@[simp, grind =] lemma mixedIntersection_apply (deg : 𝒜 d →ₗ[K] K) {α β : A} (hα : α ∈ 𝒜 1)
    (hβ : β ∈ 𝒜 1) (k : ℕ) (hk : k ≤ d) :
    mixedIntersection 𝒜 d deg hα hβ k hk =
      deg ⟨α ^ (d - k) * β ^ k, mixed_pow_mul_mem_top 𝒜 d hα hβ hk⟩ := rfl

/-- When `𝒜 (d + 1) = ⊥`, the degree-`0` primitive subspace `kahlerPrimitive 𝒜 d ℓ 0` is `⊤`. -/
lemma kahlerPrimitive_zero_eq_top (hvan : 𝒜 (d + 1) = ⊥) {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) :
    kahlerPrimitive 𝒜 d ℓ 0 = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [mem_kahlerPrimitive_iff]
  have hmem : ℓ ^ (d - 2 * 0 + 1) * x.val ∈ 𝒜 (d + 1) := by
    simpa using SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (d + 1)) x.property
  rwa [hvan, Submodule.mem_bot] at hmem

end Definitions

section OrderedDefinitions
variable {K A : Type*} [Field K] [LinearOrder K] [CommRing A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A) [SetLike.GradedMonoid 𝒜] (d : ℕ)

/-- `(A, d, deg, ℓ)` satisfies the **Hodge–Riemann bilinear relations** if for every `2 * k ≤ d`
and nonzero `x ∈ kahlerPrimitive 𝒜 d ℓ k`, `0 < (-1) ^ k * lefschetzBilin 𝒜 d deg hℓ k hk x x`. -/
def SatisfiesHodgeRiemann (deg : 𝒜 d →ₗ[K] K) {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) : Prop :=
  ∀ (k : ℕ) (hk : 2 * k ≤ d) (x : 𝒜 k), x ∈ kahlerPrimitive 𝒜 d ℓ k → x ≠ 0 →
    0 < (-1 : K) ^ k * lefschetzBilin 𝒜 d deg hℓ k hk x x

/-- Definitional equation for `GradedAlgebra.SatisfiesHodgeRiemann`. -/
lemma satisfiesHodgeRiemann_def (deg : 𝒜 d →ₗ[K] K) {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) :
    SatisfiesHodgeRiemann 𝒜 d deg hℓ =
      ∀ (k : ℕ) (hk : 2 * k ≤ d) (x : 𝒜 k), x ∈ kahlerPrimitive 𝒜 d ℓ k → x ≠ 0 →
        0 < (-1 : K) ^ k * lefschetzBilin 𝒜 d deg hℓ k hk x x := rfl

/-- Characterization of `GradedAlgebra.SatisfiesHodgeRiemann` by alternating sign positivity of
`lefschetzBilin` on nonzero primitive classes. -/
@[simp, grind =] lemma satisfiesHodgeRiemann_iff {deg : 𝒜 d →ₗ[K] K} {ℓ : A} {hℓ : ℓ ∈ 𝒜 1} :
    SatisfiesHodgeRiemann 𝒜 d deg hℓ ↔
      ∀ (k : ℕ) (hk : 2 * k ≤ d) (x : 𝒜 k), x ∈ kahlerPrimitive 𝒜 d ℓ k → x ≠ 0 →
        0 < (-1 : K) ^ k * lefschetzBilin 𝒜 d deg hℓ k hk x x := Iff.rfl

/-- `(A, d, deg, ℓ)` satisfies the **Kähler package** if it satisfies Poincaré duality, Hard
Lefschetz, and the Hodge–Riemann bilinear relations. -/
def SatisfiesKahlerPackage (deg : 𝒜 d →ₗ[K] K) {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) : Prop :=
  SatisfiesPoincareDuality 𝒜 d deg ∧ SatisfiesHardLefschetz 𝒜 d hℓ ∧
    SatisfiesHodgeRiemann 𝒜 d deg hℓ

/-- Definitional equation for `GradedAlgebra.SatisfiesKahlerPackage`. -/
lemma satisfiesKahlerPackage_def (deg : 𝒜 d →ₗ[K] K) {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) :
    SatisfiesKahlerPackage 𝒜 d deg hℓ =
      (SatisfiesPoincareDuality 𝒜 d deg ∧ SatisfiesHardLefschetz 𝒜 d hℓ ∧
        SatisfiesHodgeRiemann 𝒜 d deg hℓ) := rfl

/-- Characterization of `GradedAlgebra.SatisfiesKahlerPackage` as Poincaré duality, Hard
Lefschetz, and Hodge–Riemann. -/
@[simp, grind =] lemma satisfiesKahlerPackage_iff {deg : 𝒜 d →ₗ[K] K} {ℓ : A} {hℓ : ℓ ∈ 𝒜 1} :
    SatisfiesKahlerPackage 𝒜 d deg hℓ ↔
      SatisfiesPoincareDuality 𝒜 d deg ∧ SatisfiesHardLefschetz 𝒜 d hℓ ∧
        SatisfiesHodgeRiemann 𝒜 d deg hℓ := Iff.rfl

end OrderedDefinitions

/-! ### 3. Symmetric Betti Unimodality and Orthogonal Primitive Decomposition -/
section BettiAndPrimitive
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A) [SetLike.GradedMonoid 𝒜] (d : ℕ)

/-- Under Poincaré duality with `[FiniteDimensional K (𝒜 (d - k))]`, `𝒜 k ≃ₗ[K] 𝒜 (d - k)`. -/
noncomputable def poincareEquiv {deg : 𝒜 d →ₗ[K] K} (hPD : SatisfiesPoincareDuality 𝒜 d deg)
    (k : ℕ) (hk : k ≤ d) [FiniteDimensional K (𝒜 (d - k))] : 𝒜 k ≃ₗ[K] 𝒜 (d - k) := by
  classical
  exact (poincareDualEquiv 𝒜 d hPD k hk).trans
    (Module.Basis.ofVectorSpace K (𝒜 (d - k))).toDualEquiv.symm

/-- **Poincaré Dimension Symmetry**: `Module.rank K (𝒜 k) = Module.rank K (𝒜 (d - k))`
for `k ≤ d`. -/
theorem rank_eq_rank_sub_of_satisfiesPoincareDuality {deg : 𝒜 d →ₗ[K] K}
    (hPD : SatisfiesPoincareDuality 𝒜 d deg) (k : ℕ) (hk : k ≤ d)
    [FiniteDimensional K (𝒜 (d - k))] :
    Module.rank K (𝒜 k) = Module.rank K (𝒜 (d - k)) :=
  (poincareEquiv 𝒜 d hPD k hk).rank_eq

/-- **Poincaré Dimension Symmetry (`finrank`)**: `Module.finrank K (𝒜 k) =
Module.finrank K (𝒜 (d - k))` for `k ≤ d` when `𝒜 (d - k)` is finite-dimensional. -/
theorem finrank_eq_finrank_sub_of_satisfiesPoincareDuality {deg : 𝒜 d →ₗ[K] K}
    (hPD : SatisfiesPoincareDuality 𝒜 d deg) (k : ℕ) (hk : k ≤ d)
    [FiniteDimensional K (𝒜 (d - k))] :
    Module.finrank K (𝒜 k) = Module.finrank K (𝒜 (d - k)) :=
  (poincareEquiv 𝒜 d hPD k hk).finrank_eq

/-- Under Hard Lefschetz, `Module.rank K (𝒜 k) = Module.rank K (𝒜 (d - k))` for all `k ≤ d`. -/
theorem rank_eq_rank_sub_of_satisfiesHardLefschetz {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) (k : ℕ) (hk : k ≤ d) :
    Module.rank K (𝒜 k) = Module.rank K (𝒜 (d - k)) := by
  by_cases hk2 : 2 * k ≤ d
  · exact (hardLefschetzEquiv 𝒜 d hHL k hk2).rank_eq
  · have heq := (hardLefschetzEquiv 𝒜 d hHL (d - k) (by omega)).rank_eq
    rwa [Nat.sub_sub_self hk, eq_comm] at heq

/-- Under Hard Lefschetz, `Module.finrank K (𝒜 k) = Module.finrank K (𝒜 (d - k))` for `k ≤ d`. -/
theorem finrank_eq_finrank_sub_of_satisfiesHardLefschetz {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) (k : ℕ) (hk : k ≤ d) :
    Module.finrank K (𝒜 k) = Module.finrank K (𝒜 (d - k)) := by
  by_cases hk2 : 2 * k ≤ d
  · exact (hardLefschetzEquiv 𝒜 d hHL k hk2).finrank_eq
  · have heq := (hardLefschetzEquiv 𝒜 d hHL (d - k) (by omega)).finrank_eq
    rwa [Nat.sub_sub_self hk, eq_comm] at heq

/-- Under Hard Lefschetz, `lefschetzStepMap 𝒜 hℓ k` is injective whenever `2 * k < d`. -/
theorem injective_lefschetzStepMap {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) {k : ℕ} (hk : 2 * k < d) :
    Function.Injective (lefschetzStepMap 𝒜 hℓ k) := fun x y hxy ↦ by
  have hxy' : ℓ * x.val = ℓ * y.val := congrArg Subtype.val hxy
  refine (hHL k hk.le).1 <| Subtype.ext <| by
    rw [coe_lefschetzMap_apply, coe_lefschetzMap_apply, show d - 2 * k = (d - 2 * k - 1) + 1 by
      omega, pow_succ, mul_assoc, hxy', ← mul_assoc]

/-- **Centered-Mode Betti Unimodality**: `k ↦ Module.rank K (𝒜 k)` on `Fin (d + 1)` has mode
`⌊d / 2⌋`. -/
theorem isModeOfFin_half_rank_of_satisfiesHardLefschetz {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) :
    IsModeOfFin (fun i : Fin (d + 1) ↦ Module.rank K (𝒜 i))
      ⟨d / 2, Nat.lt_succ_of_le (Nat.div_le_self d 2)⟩ := by
  have hrev : ∀ i : Fin (d + 1), Module.rank K (𝒜 i.rev) = Module.rank K (𝒜 i) := fun i ↦ by
    rw [show (i.rev : ℕ) = d - i by rw [Fin.val_rev]; omega]
    exact (rank_eq_rank_sub_of_satisfiesHardLefschetz 𝒜 d hHL i (Nat.lt_succ_iff.mp i.isLt)).symm
  refine IsModeOfFin.of_adjacent (fun i _ hlt ↦ ?_) (fun j hj hge ↦ ?_)
  · simp only [Fin.lt_def] at hlt
    exact LinearMap.rank_le_of_injective _ (injective_lefschetzStepMap 𝒜 d hHL (by omega))
  · simp only [Fin.le_iff_val_le_val] at hge; let j1 : Fin (d + 1) := ⟨j.val + 1, hj⟩
    have hle_rev : Module.rank K (𝒜 (d - (j.val + 1))) ≤ Module.rank K (𝒜 (d - j.val)) := by
      rw [← show d - (j.val + 1) + 1 = d - j.val by omega]
      exact LinearMap.rank_le_of_injective _ (injective_lefschetzStepMap 𝒜 d hHL (by omega))
    calc
      Module.rank K (𝒜 j1) = Module.rank K (𝒜 j1.rev) := (hrev j1).symm
      _ = Module.rank K (𝒜 (d - (j.val + 1))) := by
        rw [show (j1.rev : ℕ) = d - (j.val + 1) by rw [Fin.val_rev]; dsimp [j1]; omega]
      _ ≤ Module.rank K (𝒜 (d - j.val)) := hle_rev
      _ = Module.rank K (𝒜 j.rev) := by rw [show (j.rev : ℕ) = d - j.val by rw [Fin.val_rev]; omega]
      _ = Module.rank K (𝒜 j) := hrev j

/-- **Symmetric Betti Unimodality**: `k ↦ Module.rank K (𝒜 k)` on `Fin (d + 1)` is unimodal. -/
theorem isUnimodalFin_rank_of_satisfiesHardLefschetz {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ Module.rank K (𝒜 i)) :=
  ⟨⟨d / 2, Nat.lt_succ_of_le (Nat.div_le_self d 2)⟩,
    isModeOfFin_half_rank_of_satisfiesHardLefschetz 𝒜 d hHL⟩

/-- **Centered-Mode Betti Unimodality (`finrank`)**: when every graded piece is
finite-dimensional, `k ↦ Module.finrank K (𝒜 k)` on `Fin (d + 1)` has mode `⌊d / 2⌋`. -/
theorem isModeOfFin_half_finrank_of_satisfiesHardLefschetz [∀ k, FiniteDimensional K (𝒜 k)]
    {ℓ : A} {hℓ : ℓ ∈ 𝒜 1} (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) :
    IsModeOfFin (fun i : Fin (d + 1) ↦ Module.finrank K (𝒜 i))
      ⟨d / 2, Nat.lt_succ_of_le (Nat.div_le_self d 2)⟩ := by
  have hmode := isModeOfFin_half_rank_of_satisfiesHardLefschetz 𝒜 d hHL
  rw [isModeOfFin_iff] at hmode ⊢
  refine ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
  · have h := hmode.1 i j hij hjk
    rwa [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, Nat.cast_le] at h
  · have h := hmode.2 i j hki hij
    rwa [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, Nat.cast_le] at h

/-- **Symmetric Betti Unimodality (`finrank`)**: when every graded piece is finite-dimensional,
`k ↦ Module.finrank K (𝒜 k)` on `Fin (d + 1)` is unimodal. -/
theorem isUnimodalFin_finrank_of_satisfiesHardLefschetz [∀ k, FiniteDimensional K (𝒜 k)]
    {ℓ : A} {hℓ : ℓ ∈ 𝒜 1} (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ Module.finrank K (𝒜 i)) :=
  ⟨⟨d / 2, Nat.lt_succ_of_le (Nat.div_le_self d 2)⟩,
    isModeOfFin_half_finrank_of_satisfiesHardLefschetz 𝒜 d hHL⟩

/-- Casted single-step Lefschetz map `𝒜 (k - 1) →ₗ[K] 𝒜 k` for `1 ≤ k`. -/
noncomputable def lefschetzPredMap {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) {k : ℕ} (hk1 : 1 ≤ k) :
    𝒜 (k - 1) →ₗ[K] 𝒜 k :=
  (LinearEquiv.ofEq _ _ (congrArg 𝒜 (Nat.sub_add_cancel hk1))).toLinearMap.comp
    (lefschetzStepMap 𝒜 hℓ (k - 1))

/-- Coercion evaluation equation for `GradedAlgebra.lefschetzPredMap`. -/
@[simp] lemma coe_lefschetzPredMap_apply {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) {k : ℕ} (hk1 : 1 ≤ k)
    (u : 𝒜 (k - 1)) : (lefschetzPredMap 𝒜 hℓ hk1 u : A) = ℓ * u.val := rfl

/-- When `𝒜 0 = Submodule.span K {1}`, the range of `lefschetzPredMap` at `k = 1` is
`K ∙ ⟨ℓ, hℓ⟩`. -/
lemma range_lefschetzPredMap_one_eq_span (h0 : 𝒜 0 = Submodule.span K {(1 : A)}) {ℓ : A}
    (hℓ : ℓ ∈ 𝒜 1) :
    LinearMap.range (lefschetzPredMap 𝒜 hℓ (le_rfl : 1 ≤ 1)) = Submodule.span K {⟨ℓ, hℓ⟩} := by
  ext x; simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    have hu : u.val ∈ Submodule.span K {(1 : A)} := by rw [← h0]; exact u.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
    exact ⟨c, Subtype.ext <| by change c • ℓ = ℓ * u.val; rw [← hc, mul_smul_comm, mul_one]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c • 1, (𝒜 0).smul_mem c SetLike.GradedOne.one_mem⟩, Subtype.ext <| by
      change ℓ * (c • (1 : A)) = c • ℓ; rw [mul_smul_comm, mul_one]⟩

/-- **`Q_{ℓ, k}`-Orthogonality of the Primitive Decomposition**: for `1 ≤ k`, `2 * k ≤ d`,
`u ∈ 𝒜 (k - 1)`, and `v ∈ kahlerPrimitive 𝒜 d ℓ k`, `lefschetzPredMap 𝒜 hℓ hk1 u` is
`lefschetzBilin`-orthogonal to `v`. -/
theorem lefschetzBilin_mul_eq_zero_of_mem_kahlerPrimitive (deg : 𝒜 d →ₗ[K] K) {ℓ : A}
    (hℓ : ℓ ∈ 𝒜 1) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d) (u : 𝒜 (k - 1)) {v : 𝒜 k}
    (hv : v ∈ kahlerPrimitive 𝒜 d ℓ k) :
    lefschetzBilin 𝒜 d deg hℓ k hk2 (lefschetzPredMap 𝒜 hℓ hk1 u) v = 0 := by
  have hv0 : ℓ ^ (d - 2 * k + 1) * v.val = 0 := (mem_kahlerPrimitive_iff 𝒜 d).mp hv
  rw [lefschetzBilin_apply]
  have hzero : ℓ ^ (d - 2 * k) * ((lefschetzPredMap 𝒜 hℓ hk1 u : A) * v.val) = 0 := by
    rw [coe_lefschetzPredMap_apply,
      show ℓ ^ (d - 2 * k) * (ℓ * u.val * v.val) = u.val * ((ℓ ^ (d - 2 * k) * ℓ) * v.val) by ring,
      ← pow_succ, hv0, mul_zero]
  exact (congrArg deg (Subtype.ext hzero)).trans (map_zero deg)

/-- **Lefschetz Primitive Direct-Sum Splitting**: under Hard Lefschetz, for `1 ≤ k` and `2 * k ≤ d`,
`IsCompl (LinearMap.range (lefschetzPredMap 𝒜 hℓ hk1)) (kahlerPrimitive 𝒜 d ℓ k)`. -/
theorem isCompl_map_mul_kahlerPrimitive {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d) :
    IsCompl (LinearMap.range (lefschetzPredMap 𝒜 hℓ hk1)) (kahlerPrimitive 𝒜 d ℓ k) := by
  have hk_pred : 2 * (k - 1) ≤ d := by omega
  have hexp : d - 2 * (k - 1) = (d - 2 * k + 1) + 1 := by omega
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rintro x ⟨u, rfl⟩ hxP
    rw [mem_kahlerPrimitive_iff, coe_lefschetzPredMap_apply] at hxP
    have hLu0 : lefschetzMap 𝒜 d hℓ (k - 1) hk_pred u = 0 := by
      ext; rw [coe_lefschetzMap_apply, Submodule.coe_zero, hexp, pow_succ, mul_assoc, hxP]
    rw [(hHL (k - 1) hk_pred).1 (hLu0.trans (map_zero _).symm), map_zero]
  · refine eq_top_iff.mpr fun w _ ↦ ?_
    have hw_mem : ℓ ^ (d - 2 * k + 1) * w.val ∈ 𝒜 (d - (k - 1)) := by
      have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (d - 2 * k + 1)) w.property
      rwa [show d - 2 * k + 1 + k = d - (k - 1) by omega] at h
    obtain ⟨u, hu⟩ := (hHL (k - 1) hk_pred).2 ⟨ℓ ^ (d - 2 * k + 1) * w.val, hw_mem⟩
    have hu_val : ℓ ^ (d - 2 * (k - 1)) * u.val = ℓ ^ (d - 2 * k + 1) * w.val :=
        congrArg Subtype.val hu
    refine Submodule.mem_sup.mpr ⟨lefschetzPredMap 𝒜 hℓ hk1 u, LinearMap.mem_range_self _ u,
      w - lefschetzPredMap 𝒜 hℓ hk1 u, ?_, add_sub_cancel _ _⟩
    rw [mem_kahlerPrimitive_iff, Submodule.coe_sub, coe_lefschetzPredMap_apply, mul_sub,
      show ℓ ^ (d - 2 * k + 1) * (ℓ * u.val) = ℓ ^ (d - 2 * (k - 1)) * u.val by
        rw [hexp, pow_succ (a := ℓ) (n := d - 2 * k + 1), mul_assoc],
      hu_val, sub_self]

/-- **Degree-`1` Primitive Line–Hyperplane Splitting**: when `2 ≤ d` and `𝒜 0 = K · 1`, Hard
Lefschetz yields `IsCompl (K ∙ ⟨ℓ, hℓ⟩) (kahlerPrimitive 𝒜 d ℓ 1)` inside `𝒜 1`. -/
theorem isCompl_span_kahlerPrimitive_one (h0 : 𝒜 0 = Submodule.span K {(1 : A)})
    (hd : 2 ≤ d) {ℓ : A} {hℓ : ℓ ∈ 𝒜 1} (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) :
    IsCompl (Submodule.span K {⟨ℓ, hℓ⟩}) (kahlerPrimitive 𝒜 d ℓ 1) := by
  rw [← range_lefschetzPredMap_one_eq_span 𝒜 h0 hℓ]
  exact isCompl_map_mul_kahlerPrimitive 𝒜 d hHL le_rfl (by omega)

end BettiAndPrimitive

/-! ### 4. Degree-`1` Strict Lorentzian Signature and Intersection Log-Concavity -/
section OrientationPositivity
variable {K A : Type*} [Field K] [LinearOrder K] [CommRing A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A) [SetLike.GradedMonoid 𝒜] (d : ℕ)

/-- **Degree-`0` Orientation Positivity**: if `(A, d, deg, ℓ)` satisfies Hodge–Riemann with
`𝒜 (d + 1) = ⊥` and `(1 : A) ≠ 0`, then `0 < deg ⟨ℓ ^ d, ...⟩`. -/
theorem deg_pow_pos_of_satisfiesHodgeRiemann (hvan : 𝒜 (d + 1) = ⊥) (hone : (1 : A) ≠ 0)
    {deg : 𝒜 d →ₗ[K] K} {ℓ : A} {hℓ : ℓ ∈ 𝒜 1} (hHR : SatisfiesHodgeRiemann 𝒜 d deg hℓ) :
    0 < deg ⟨ℓ ^ d, pow_mem_of_mem_one 𝒜 hℓ d⟩ := by
  let one0 : 𝒜 0 := ⟨1, SetLike.GradedOne.one_mem⟩
  have hpos := hHR 0 (Nat.zero_le d) one0
    (by rw [kahlerPrimitive_zero_eq_top 𝒜 d hvan hℓ]; trivial)
    (fun h ↦ hone (congrArg Subtype.val h))
  rw [pow_zero, one_mul, lefschetzBilin_apply] at hpos
  rwa [show (⟨ℓ ^ (d - 2 * 0) * (one0.val * one0.val),
      pow_sub_two_mul_mul_mem_top 𝒜 d hℓ (Nat.zero_le d) one0.property one0.property⟩ : 𝒜 d) =
      ⟨ℓ ^ d, pow_mem_of_mem_one 𝒜 hℓ d⟩ by ext; simp [one0]] at hpos

/-- Corollary under the Kähler package when `[Nontrivial A]` and `𝒜 (d + 1) = ⊥`. -/
theorem deg_pow_pos_of_satisfiesKahlerPackage [Nontrivial A] (hvan : 𝒜 (d + 1) = ⊥)
    {deg : 𝒜 d →ₗ[K] K} {ℓ : A} {hℓ : ℓ ∈ 𝒜 1} (hKP : SatisfiesKahlerPackage 𝒜 d deg hℓ) :
    0 < deg ⟨ℓ ^ d, pow_mem_of_mem_one 𝒜 hℓ d⟩ :=
  deg_pow_pos_of_satisfiesHodgeRiemann 𝒜 d hvan one_ne_zero hKP.2.2

end OrientationPositivity

section LefschetzSelfEval
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A) [SetLike.GradedMonoid 𝒜] (d : ℕ)
private lemma lefschetzBilin_one_self_eq_deg_pow {deg : 𝒜 d →ₗ[K] K} {ℓ : A} (hℓ : ℓ ∈ 𝒜 1)
    (hd : 2 ≤ d) :
    lefschetzBilin 𝒜 d deg hℓ 1 (by omega) ⟨ℓ, hℓ⟩ ⟨ℓ, hℓ⟩ =
      deg ⟨ℓ ^ d, pow_mem_of_mem_one 𝒜 hℓ d⟩ := by
  rw [lefschetzBilin_apply]; congr 1; apply Subtype.ext
  change ℓ ^ (d - 2 * 1) * (ℓ * ℓ) = ℓ ^ d
  rw [← sq, ← pow_add, show d - 2 * 1 + 2 = d by omega]
end LefschetzSelfEval

section LorentzianAndLogConcave
variable {K A : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [CommRing A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A) [SetLike.GradedMonoid 𝒜] (d : ℕ)

/-- **Degree-`1` Positive Inertia Index `sigPos = 1`**: under the Kähler package in degree `d ≥ 2`
with `[Nontrivial A]`, `𝒜 0 = K · 1`, `𝒜 (d + 1) = ⊥`, and `[FiniteDimensional K (𝒜 1)]`,
`sigPos (lefschetzBilin 𝒜 d deg hℓ 1 _).toQuadraticMap = 1`. -/
theorem sigPos_lefschetzBilin_one_eq_one [Nontrivial A] (h0 : 𝒜 0 = Submodule.span K {(1 : A)})
    (hvan : 𝒜 (d + 1) = ⊥) (hd : 2 ≤ d) [FiniteDimensional K (𝒜 1)]
    {deg : 𝒜 d →ₗ[K] K} {ℓ : A} {hℓ : ℓ ∈ 𝒜 1} (hKP : SatisfiesKahlerPackage 𝒜 d deg hℓ) :
    sigPos (lefschetzBilin 𝒜 d deg hℓ 1 (by omega)).toQuadraticMap = 1 := by
  have hd1 : 2 * 1 ≤ d := by omega
  have hdeg_pos := deg_pow_pos_of_satisfiesKahlerPackage 𝒜 d hvan hKP
  let L1 : 𝒜 1 := ⟨ℓ, hℓ⟩; let B1 := lefschetzBilin 𝒜 d deg hℓ 1 hd1
  have hQ_L1 : B1 L1 L1 = deg ⟨ℓ ^ d, pow_mem_of_mem_one 𝒜 hℓ d⟩ :=
    lefschetzBilin_one_self_eq_deg_pow 𝒜 d hℓ hd (deg := deg)
  have hL1_ne : L1 ≠ 0 := fun h0L ↦ hdeg_pos.ne (by rw [← hQ_L1, h0L, map_zero])
  have hcompl := isCompl_span_kahlerPrimitive_one 𝒜 d h0 hd hKP.2.1; let Q1 := B1.toQuadraticMap
  have hpos_span : (Q1.restrict (Submodule.span K {L1})).PosDef := fun ⟨v, hv⟩ hv0 ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply]
    change 0 < B1 (c • L1) (c • L1)
    rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, hQ_L1, ← mul_assoc]
    exact mul_pos (mul_self_pos.mpr fun hc ↦ hv0 (by simp [hc])) hdeg_pos
  have hneg_prim : ∀ v ∈ kahlerPrimitive 𝒜 d ℓ 1, Q1 v ≤ 0 := fun v hv ↦ by
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hhr := hKP.2.2 1 hd1 v hv hv0; rw [pow_one, neg_one_mul, neg_pos] at hhr; exact hhr.le
  exact (QuadraticForm.sigPos_eq_finrank_of_isCompl_of_posDef Q1 hcompl hpos_span hneg_prim).trans
    (finrank_span_singleton hL1_ne)

/-- **Degree-`1` Negative Inertia Index `sigNeg + 1 = finrank(𝒜 1)`**: under the hypotheses of
`sigPos_lefschetzBilin_one_eq_one`,
`sigNeg (lefschetzBilin 𝒜 d deg hℓ 1 _).toQuadraticMap + 1 = Module.finrank K (𝒜 1)`. -/
theorem sigNeg_lefschetzBilin_one_add_one_eq_finrank [Nontrivial A]
    (h0 : 𝒜 0 = Submodule.span K {(1 : A)}) (hvan : 𝒜 (d + 1) = ⊥) (hd : 2 ≤ d)
    [FiniteDimensional K (𝒜 1)] {deg : 𝒜 d →ₗ[K] K} {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hKP : SatisfiesKahlerPackage 𝒜 d deg hℓ) :
    sigNeg (lefschetzBilin 𝒜 d deg hℓ 1 (by omega)).toQuadraticMap + 1 =
      Module.finrank K (𝒜 1) := by
  have hd1 : 2 * 1 ≤ d := by omega
  have hdeg_pos := deg_pow_pos_of_satisfiesKahlerPackage 𝒜 d hvan hKP
  let L1 : 𝒜 1 := ⟨ℓ, hℓ⟩; let B1 := lefschetzBilin 𝒜 d deg hℓ 1 hd1
  have hQ_L1 : B1 L1 L1 = deg ⟨ℓ ^ d, pow_mem_of_mem_one 𝒜 hℓ d⟩ :=
    lefschetzBilin_one_self_eq_deg_pow 𝒜 d hℓ hd (deg := deg)
  have hL1_ne : L1 ≠ 0 := fun h0L ↦ hdeg_pos.ne (by rw [← hQ_L1, h0L, map_zero])
  have hcompl := isCompl_span_kahlerPrimitive_one 𝒜 d h0 hd hKP.2.1
  let Q1 := B1.toQuadraticMap
  have hneg_prim : ((-Q1).restrict (kahlerPrimitive 𝒜 d ℓ 1)).PosDef := fun ⟨v, hv⟩ hv0 ↦ by
    have hhr := hKP.2.2 1 hd1 v hv (fun h ↦ hv0 (Subtype.ext h))
    rw [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply]
    simpa [B1, pow_one] using hhr
  have hnonneg_span : ∀ v ∈ Submodule.span K {L1}, 0 ≤ Q1 v := fun v hv ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [LinearMap.BilinMap.toQuadraticMap_apply]; change 0 ≤ B1 (c • L1) (c • L1)
    rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, hQ_L1, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg c) hdeg_pos.le
  have hsig := QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef Q1 hcompl.symm
    hneg_prim hnonneg_span
  have hdim := Submodule.finrank_add_eq_of_isCompl hcompl.symm
  rwa [finrank_span_singleton hL1_ne, ← hsig] at hdim

/-- **Degree-`1` Negative Inertia Index `sigNeg + 1 = card ι`**: basis specialization of
`sigNeg_lefschetzBilin_one_add_one_eq_finrank` for any finite basis `b : Module.Basis ι K (𝒜 1)`. -/
theorem sigNeg_lefschetzBilin_one_add_one_eq_card [Nontrivial A]
    (h0 : 𝒜 0 = Submodule.span K {(1 : A)}) (hvan : 𝒜 (d + 1) = ⊥) (hd : 2 ≤ d)
    [FiniteDimensional K (𝒜 1)] {deg : 𝒜 d →ₗ[K] K} {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hKP : SatisfiesKahlerPackage 𝒜 d deg hℓ) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K (𝒜 1)) :
    sigNeg (lefschetzBilin 𝒜 d deg hℓ 1 (by omega)).toQuadraticMap + 1 = Fintype.card ι :=
  (sigNeg_lefschetzBilin_one_add_one_eq_finrank 𝒜 d h0 hvan hd hKP).trans
    (Module.finrank_eq_card_basis b)

/-- **Degree-`1` Hodge–Riemann Reverse Cauchy–Schwarz Inequality**: under the Kähler package in
degree `d ≥ 2`, `Q_{ℓ, 1}(x, x) * Q_{ℓ, 1}(y, y) ≤ Q_{ℓ, 1}(x, y) ^ 2` for `0 ≤ Q_{ℓ, 1}(x, x)`. -/
theorem deg_pow_sub_two_mul_le_sq [Nontrivial A] (h0 : 𝒜 0 = Submodule.span K {(1 : A)})
    (hvan : 𝒜 (d + 1) = ⊥) (hd : 2 ≤ d) [FiniteDimensional K (𝒜 1)]
    {deg : 𝒜 d →ₗ[K] K} {ℓ : A} {hℓ : ℓ ∈ 𝒜 1} (hKP : SatisfiesKahlerPackage 𝒜 d deg hℓ)
    {x y : 𝒜 1} (hx : 0 ≤ lefschetzBilin 𝒜 d deg hℓ 1 (by omega) x x) :
    lefschetzBilin 𝒜 d deg hℓ 1 (by omega) x x *
      lefschetzBilin 𝒜 d deg hℓ 1 (by omega) y y ≤
      (lefschetzBilin 𝒜 d deg hℓ 1 (by omega) x y) ^ 2 :=
  LinearMap.BilinForm.mul_self_le_sq_of_sigPos_le_one _
    (isSymm_lefschetzBilin 𝒜 d deg hℓ 1 (by omega))
    (sigPos_lefschetzBilin_one_eq_one 𝒜 d h0 hvan hd hKP).le hx

/-- **Khovanskii–Teissier Mixed-Intersection Log-Concavity**: if `α, β ∈ 𝒜 1` satisfy
`sigPos (mixedWeightBilin 𝒜 d deg hα hβ k hk).toQuadraticMap ≤ 1` and
`0 ≤ mixedIntersection 𝒜 d deg hα hβ k _` at step `k` (`k + 2 ≤ d`), then
`m_k * m_{k + 2} ≤ m_{k + 1} ^ 2`. -/
theorem mixedIntersection_logConcave [FiniteDimensional K (𝒜 1)] (deg : 𝒜 d →ₗ[K] K) {α β : A}
    (hα : α ∈ 𝒜 1) (hβ : β ∈ 𝒜 1) {k : ℕ} (hk : k + 2 ≤ d)
    (hsig : sigPos (mixedWeightBilin 𝒜 d deg hα hβ k hk).toQuadraticMap ≤ 1)
    (hnn : 0 ≤ mixedIntersection 𝒜 d deg hα hβ k (by omega)) :
    mixedIntersection 𝒜 d deg hα hβ k (by omega) *
      mixedIntersection 𝒜 d deg hα hβ (k + 2) hk ≤
      (mixedIntersection 𝒜 d deg hα hβ (k + 1) (by omega)) ^ 2 := by
  let B := mixedWeightBilin 𝒜 d deg hα hβ k hk
  have hBsymm : B.IsSymm :=
      ⟨fun u v ↦ by simp only [B, mixedWeightBilin_apply, mul_comm u.val v.val]⟩
  have hαα : B ⟨α, hα⟩ ⟨α, hα⟩ = mixedIntersection 𝒜 d deg hα hβ k (by omega) := by
    simp only [B, mixedWeightBilin_apply, mixedIntersection_apply]; congr 1; apply Subtype.ext
    change α ^ (d - 2 - k) * β ^ k * (α * α) = α ^ (d - k) * β ^ k
    rw [show d - k = (d - 2 - k) + 2 by omega, pow_add, sq]; ring
  have hββ : B ⟨β, hβ⟩ ⟨β, hβ⟩ = mixedIntersection 𝒜 d deg hα hβ (k + 2) hk := by
    simp only [B, mixedWeightBilin_apply, mixedIntersection_apply]; congr 1; apply Subtype.ext
    change α ^ (d - 2 - k) * β ^ k * (β * β) = α ^ (d - (k + 2)) * β ^ (k + 2)
    rw [show d - (k + 2) = d - 2 - k by omega, pow_add, sq]; ring
  have hαβ : B ⟨α, hα⟩ ⟨β, hβ⟩ = mixedIntersection 𝒜 d deg hα hβ (k + 1) (by omega) := by
    simp only [B, mixedWeightBilin_apply, mixedIntersection_apply]; congr 1; apply Subtype.ext
    change α ^ (d - 2 - k) * β ^ k * (α * β) = α ^ (d - (k + 1)) * β ^ (k + 1)
    rw [show d - (k + 1) = (d - 2 - k) + 1 by omega, pow_succ, pow_succ]; ring
  have hcs := LinearMap.BilinForm.mul_self_le_sq_of_sigPos_le_one B hBsymm hsig
    (y := ⟨β, hβ⟩) (hαα ▸ hnn)
  rwa [hαα, hββ, hαβ] at hcs

end LorentzianAndLogConcave

/-! ### 5. Concrete Truncated-Polynomial Kähler Models and Non-Kähler Separation -/
section TruncatedPolynomialModel
variable (K : Type*) [Field K]

/-- Monomial degree-`k` submodule `K · X^k` of the univariate polynomial algebra `K[X]`. -/
noncomputable def polyMonomialPiece (k : ℕ) : Submodule K K[X] :=
  LinearMap.range (Polynomial.monomial k : K →ₗ[K] K[X])

/-- Multiplicative grading compatibility for `polyMonomialPiece K`. -/
instance instGradedMonoidPolyMonomialPiece : SetLike.GradedMonoid (polyMonomialPiece K) where
  one_mem := ⟨1, by simp⟩
  mul_mem i j _ _ := by
    rintro ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, (Polynomial.monomial_mul_monomial (n := i) (m := j) a b).symm⟩

/-- `polyMonomialPiece K` forms an internal direct-sum decomposition of `K[X]`. -/
theorem isInternal_polyMonomialPiece : DirectSum.IsInternal (polyMonomialPiece K) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨fun i ↦ ?_, ?_⟩
  · rw [Submodule.disjoint_def]; intro p hp hq; obtain ⟨a, rfl⟩ := hp
    have hle : (⨆ j ≠ i, polyMonomialPiece K j) ≤ LinearMap.ker (Polynomial.lcoeff K i) :=
      iSup₂_le fun j hji _ ⟨b, hb⟩ ↦ hb ▸ Polynomial.coeff_monomial_of_ne b hji.symm
    have hcoeff : (Polynomial.monomial i a).coeff i = 0 := hle hq
    rw [Polynomial.coeff_monomial_same] at hcoeff; simp [hcoeff]
  · refine eq_top_iff.mpr fun p _ ↦ ?_
    rw [p.as_sum_support]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.mem_iSup_of_mem k ⟨p.coeff k, rfl⟩

/-- Standard `ℕ`-graded algebra structure on `K[X]`. -/
@[instance_reducible]
noncomputable def polyGradedAlgebra : GradedAlgebra (polyMonomialPiece K) :=
  DirectSum.IsInternal.gradedAlgebra (isInternal_polyMonomialPiece K)
attribute [local instance] polyGradedAlgebra
/-- Ideal `(X ^ (d + 1))` of `K[X]` defining the truncated polynomial model of top degree `d`. -/
noncomputable def truncPolyIdeal (d : ℕ) : Ideal K[X] :=
  Ideal.span {(Polynomial.X : K[X]) ^ (d + 1)}

/-- Homogeneity of `truncPolyIdeal K d` with respect to `polyMonomialPiece K`. -/
lemma isHomogeneous_truncPolyIdeal (d : ℕ) :
    (truncPolyIdeal K d).IsHomogeneous (polyMonomialPiece K) := by
  let _ : GradedAlgebra (polyMonomialPiece K) := polyGradedAlgebra K
  rw [truncPolyIdeal]; refine Ideal.homogeneous_span _ _ ?_
  rintro p hp; rw [Set.mem_singleton_iff.mp hp]
  exact ⟨d + 1, ⟨1, Polynomial.monomial_one_right_eq_X_pow (d + 1)⟩⟩

/-- Truncated univariate polynomial algebra $K[X] / (X^{d + 1})$. -/
abbrev TruncPoly (d : ℕ) : Type _ := K[X] ⧸ truncPolyIdeal K d

/-- Induced `ℕ`-grading on `TruncPoly K d = K[X] ⧸ (X ^ (d + 1))`. -/
noncomputable def truncPolyPiece (d k : ℕ) : Submodule K (TruncPoly K d) :=
  TauCeti.GradedAlgebra.quotientPiece (polyMonomialPiece K) (truncPolyIdeal K d) k

/-- Internal `ℕ`-graded `K`-algebra structure on `TruncPoly K d`. -/
@[instance_reducible]
noncomputable def truncPolyGradedAlgebra (d : ℕ) : GradedAlgebra (truncPolyPiece K d) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (polyMonomialPiece K) (truncPolyIdeal K d)
    (isHomogeneous_truncPolyIdeal K d)

/-- `truncPolyPiece K d` forms an internal direct-sum decomposition of `TruncPoly K d`. -/
theorem isInternal_truncPolyPiece (d : ℕ) : DirectSum.IsInternal (truncPolyPiece K d) :=
  (truncPolyGradedAlgebra K d).isInternal

/-- Multiplicative grading compatibility on `TruncPoly K d`. -/
instance instGradedMonoidTruncPolyPiece (d : ℕ) : SetLike.GradedMonoid (truncPolyPiece K d) :=
  (truncPolyGradedAlgebra K d).toGradedMonoid

/-- Canonical hyperplane generator $\bar{X} \in (K[X] / (X^{d + 1}))^1$. -/
noncomputable def truncPolyClass (d : ℕ) : TruncPoly K d :=
  Ideal.Quotient.mk (truncPolyIdeal K d) Polynomial.X

/-- `truncPolyClass K d` belongs to `truncPolyPiece K d 1`. -/
lemma truncPolyClass_mem_one (d : ℕ) : truncPolyClass K d ∈ truncPolyPiece K d 1 :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece (polyMonomialPiece K) (truncPolyIdeal K d)
    ⟨1, by simpa using Polynomial.monomial_one_right_eq_X_pow 1⟩

/-- Coefficient extraction functional `TruncPoly K d →ₗ[K] K` at degree `k ≤ d`. -/
noncomputable def truncPolyCoeff (d k : ℕ) (hk : k ≤ d) : TruncPoly K d →ₗ[K] K where
  toFun := Quot.lift (fun p : K[X] ↦ p.coeff k) (fun p q hpq ↦ by
    have hmem : p - q ∈ truncPolyIdeal K d := (Submodule.quotientRel_def _).mp hpq
    rw [truncPolyIdeal, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hmem
    have h1 := hmem k (Nat.lt_succ_of_le hk); rwa [Polynomial.coeff_sub, sub_eq_zero] at h1)
  map_add' x y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y; exact Polynomial.coeff_add p q k
  map_smul' r x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; exact AddMonoidAlgebra.coeff_smul_apply r p k

/-- Evaluation of `truncPolyCoeff K d k hk` on a quotient class `mk p`. -/
@[simp] lemma truncPolyCoeff_mk (d k : ℕ) (hk : k ≤ d) (p : K[X]) :
    truncPolyCoeff K d k hk (Ideal.Quotient.mk (truncPolyIdeal K d) p) = p.coeff k := rfl

/-- Explicit `1`-dimensional linear isomorphism `K ≃ₗ[K] truncPolyPiece K d k` for `k ≤ d`. -/
noncomputable def truncPolyPieceEquiv (d k : ℕ) (hk : k ≤ d) :
    K ≃ₗ[K] truncPolyPiece K d k where
  toFun c := ⟨Ideal.Quotient.mk (truncPolyIdeal K d) (Polynomial.monomial k c),
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ⟨c, rfl⟩⟩
  map_add' c₁ c₂ := by ext; simp [map_add]
  map_smul' r c := by
    ext; change Ideal.Quotient.mk (truncPolyIdeal K d) (Polynomial.monomial k (r * c)) =
      r • Ideal.Quotient.mk (truncPolyIdeal K d) (Polynomial.monomial k c)
    rw [← smul_eq_mul, LinearMap.map_smul]; rfl
  invFun x := truncPolyCoeff K d k hk x.val
  left_inv c := by simp
  right_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx; ext; simp

/-- Coercion evaluation equation for `GradedAlgebra.truncPolyPieceEquiv`. -/
@[simp] lemma coe_truncPolyPieceEquiv_apply (d k : ℕ) (hk : k ≤ d) (c : K) :
    (truncPolyPieceEquiv K d k hk c : TruncPoly K d) =
      Ideal.Quotient.mk (truncPolyIdeal K d) (Polynomial.monomial k c) := rfl

/-- Vanishing of `truncPolyPiece K d k` above top degree (`d < k`). -/
@[simp] theorem truncPolyPiece_eq_bot_of_gt (d : ℕ) {k : ℕ} (hk : d < k) :
    truncPolyPiece K d k = ⊥ := by
  rw [truncPolyPiece, TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]
  rintro _ ⟨c, rfl⟩; rw [truncPolyIdeal, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  exact fun j hj ↦ Polynomial.coeff_monomial_of_ne c (by omega)

/-- Canonical orientation `deg : truncPolyPiece K d d →ₗ[K] K` sending $\bar{X}^d$ to `1`. -/
noncomputable def truncPolyDeg (d : ℕ) : truncPolyPiece K d d →ₗ[K] K :=
  (truncPolyPieceEquiv K d d le_rfl).symm.toLinearMap

/-- Normalization of `truncPolyDeg K d` on the top power $\bar{X}^d$. -/
@[simp] lemma truncPolyDeg_pow (d : ℕ) :
    truncPolyDeg K d
      ⟨truncPolyClass K d ^ d, pow_mem_of_mem_one (truncPolyPiece K d)
        (truncPolyClass_mem_one K d) d⟩ = 1 := by
  change truncPolyCoeff K d d le_rfl
    (Ideal.Quotient.mk (truncPolyIdeal K d) Polynomial.X ^ d) = 1
  rw [← map_pow, truncPolyCoeff_mk, Polynomial.coeff_X_pow_self]

private lemma truncPolyDeg_monomial_mul (d : ℕ) {i j : ℕ} (hij : i + j = d) (a b : K)
    (hm : Ideal.Quotient.mk (truncPolyIdeal K d) (Polynomial.monomial i a) *
        Ideal.Quotient.mk (truncPolyIdeal K d) (Polynomial.monomial j b) ∈
      truncPolyPiece K d d) :
    truncPolyDeg K d ⟨Ideal.Quotient.mk (truncPolyIdeal K d) (Polynomial.monomial i a) *
        Ideal.Quotient.mk (truncPolyIdeal K d) (Polynomial.monomial j b), hm⟩ = a * b := by
  change truncPolyCoeff K d d le_rfl (Ideal.Quotient.mk (truncPolyIdeal K d)
    (Polynomial.monomial i a * Polynomial.monomial j b)) = a * b
  rw [Polynomial.monomial_mul_monomial, hij, truncPolyCoeff_mk, Polynomial.coeff_monomial_same]

/-- Every truncated polynomial algebra `(TruncPoly K d, d, truncPolyDeg K d)` satisfies Poincaré
duality. -/
theorem satisfiesPoincareDuality_truncPoly (d : ℕ) :
    SatisfiesPoincareDuality (truncPolyPiece K d) d (truncPolyDeg K d) := by
  intro k hk; refine ⟨fun x₁ x₂ hEq ↦ ?_, fun φ ↦ ?_⟩
  · obtain ⟨c₁, rfl⟩ := (truncPolyPieceEquiv K d k hk).surjective x₁
    obtain ⟨c₂, rfl⟩ := (truncPolyPieceEquiv K d k hk).surjective x₂
    have hval := LinearMap.congr_fun hEq (truncPolyPieceEquiv K d (d - k) (Nat.sub_le d k) 1)
    simp only [poincarePairing_apply, coe_truncPolyPieceEquiv_apply] at hval
    rw [truncPolyDeg_monomial_mul K d (Nat.add_sub_of_le hk) c₁ 1 _,
      truncPolyDeg_monomial_mul K d (Nat.add_sub_of_le hk) c₂ 1 _, mul_one, mul_one] at hval
    rw [hval]
  · let a : K := φ (truncPolyPieceEquiv K d (d - k) (Nat.sub_le d k) 1)
    refine ⟨truncPolyPieceEquiv K d k hk a, LinearMap.ext fun y ↦ ?_⟩
    obtain ⟨b, rfl⟩ := (truncPolyPieceEquiv K d (d - k) (Nat.sub_le d k)).surjective y
    have hb_eq : truncPolyPieceEquiv K d (d - k) (Nat.sub_le d k) b =
        b • truncPolyPieceEquiv K d (d - k) (Nat.sub_le d k) 1 := by
      rw [← LinearEquiv.map_smul, smul_eq_mul, mul_one]
    simp only [poincarePairing_apply, coe_truncPolyPieceEquiv_apply]
    rw [truncPolyDeg_monomial_mul K d (Nat.add_sub_of_le hk) a b _, hb_eq, map_smul,
      smul_eq_mul, mul_comm]

/-- Every truncated polynomial algebra `(TruncPoly K d, d, truncPolyClass K d)` satisfies Hard
Lefschetz. -/
theorem satisfiesHardLefschetz_truncPoly (d : ℕ) :
    SatisfiesHardLefschetz (truncPolyPiece K d) d (truncPolyClass_mem_one K d) := by
  intro k hk
  have hcomp : ∀ c : K, lefschetzMap (truncPolyPiece K d) d (truncPolyClass_mem_one K d) k hk
      (truncPolyPieceEquiv K d k (by omega) c) =
      truncPolyPieceEquiv K d (d - k) (Nat.sub_le d k) c := fun c ↦ by
    ext; change Ideal.Quotient.mk (truncPolyIdeal K d) Polynomial.X ^ (d - 2 * k) *
        Ideal.Quotient.mk (truncPolyIdeal K d) (Polynomial.monomial k c) =
      Ideal.Quotient.mk (truncPolyIdeal K d) (Polynomial.monomial (d - k) c)
    rw [← map_pow, ← map_mul, ← Polynomial.monomial_one_right_eq_X_pow,
      Polynomial.monomial_mul_monomial, one_mul, show d - 2 * k + k = d - k by omega]
  refine ⟨fun x₁ x₂ hEq ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨c₁, rfl⟩ := (truncPolyPieceEquiv K d k (by omega)).surjective x₁
    obtain ⟨c₂, rfl⟩ := (truncPolyPieceEquiv K d k (by omega)).surjective x₂
    rw [hcomp, hcomp] at hEq
    exact congrArg (truncPolyPieceEquiv K d k (by omega))
      ((truncPolyPieceEquiv K d (d - k) (Nat.sub_le d k)).injective hEq)
  · obtain ⟨c, rfl⟩ := (truncPolyPieceEquiv K d (d - k) (Nat.sub_le d k)).surjective y
    exact ⟨truncPolyPieceEquiv K d k (by omega) c, hcomp c⟩

/-- In `TruncPoly K d`, every positive-degree primitive subspace `P_ℓ^k` (`1 ≤ k`, `2 * k ≤ d`)
vanishes (`= ⊥`). -/
theorem kahlerPrimitive_truncPoly_eq_bot (d : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d) :
    kahlerPrimitive (truncPolyPiece K d) d (truncPolyClass K d) k = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  obtain ⟨c, rfl⟩ := (truncPolyPieceEquiv K d k (by omega)).surjective x
  rw [mem_kahlerPrimitive_iff] at hx
  have hprod : truncPolyClass K d ^ (d - 2 * k + 1) *
      (truncPolyPieceEquiv K d k (by omega) c : TruncPoly K d) =
      Ideal.Quotient.mk (truncPolyIdeal K d) (Polynomial.monomial (d - k + 1) c) := by
    change Ideal.Quotient.mk (truncPolyIdeal K d) Polynomial.X ^ (d - 2 * k + 1) *
        Ideal.Quotient.mk (truncPolyIdeal K d) (Polynomial.monomial k c) = _
    rw [← map_pow, ← map_mul, ← Polynomial.monomial_one_right_eq_X_pow,
      Polynomial.monomial_mul_monomial, one_mul, show d - 2 * k + 1 + k = d - k + 1 by omega]
  have hcoeff := congrArg (truncPolyCoeff K d (d - k + 1) (by omega)) (hprod ▸ hx)
  rw [truncPolyCoeff_mk, Polynomial.coeff_monomial_same, map_zero] at hcoeff
  rw [hcoeff, map_zero]; exact Submodule.zero_mem ⊥

/-- Over any linearly ordered field `K` and any `d : ℕ`, `(K[X] ⧸ (X ^ (d + 1)), d, truncPolyDeg,
truncPolyClass)` satisfies the **Kähler package**. -/
theorem satisfiesKahlerPackage_truncPoly [LinearOrder K] [IsStrictOrderedRing K] (d : ℕ) :
    SatisfiesKahlerPackage (truncPolyPiece K d) d (truncPolyDeg K d)
      (truncPolyClass_mem_one K d) := by
  refine ⟨satisfiesPoincareDuality_truncPoly K d, satisfiesHardLefschetz_truncPoly K d, ?_⟩
  intro k hk x hxP hx0
  rcases eq_or_ne k 0 with rfl | hk_pos
  · obtain ⟨c, rfl⟩ := (truncPolyPieceEquiv K d 0 (Nat.zero_le d)).surjective x
    have hc0 : c ≠ 0 := fun hc ↦ hx0 (by simp [hc])
    rw [pow_zero, one_mul, lefschetzBilin_apply]
    have hval : truncPolyDeg K d
        ⟨truncPolyClass K d ^ (d - 2 * 0) *
          ((truncPolyPieceEquiv K d 0 (Nat.zero_le d) c : TruncPoly K d) *
            (truncPolyPieceEquiv K d 0 (Nat.zero_le d) c : TruncPoly K d)),
          pow_sub_two_mul_mul_mem_top (truncPolyPiece K d) d (truncPolyClass_mem_one K d) hk
            (truncPolyPieceEquiv K d 0 (Nat.zero_le d) c).property
            (truncPolyPieceEquiv K d 0 (Nat.zero_le d) c).property⟩ = c * c := by
      change truncPolyCoeff K d d le_rfl
        (Ideal.Quotient.mk (truncPolyIdeal K d) Polynomial.X ^ d *
          (Ideal.Quotient.mk (truncPolyIdeal K d) (Polynomial.monomial 0 c) *
            Ideal.Quotient.mk (truncPolyIdeal K d) (Polynomial.monomial 0 c))) = c * c
      rw [← map_pow, ← map_mul, ← map_mul, ← Polynomial.monomial_one_right_eq_X_pow,
        Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, one_mul, add_zero,
        add_zero, truncPolyCoeff_mk, Polynomial.coeff_monomial_same]
    rw [hval]; exact mul_self_pos.mpr hc0
  · rw [kahlerPrimitive_truncPoly_eq_bot K d (Nat.pos_of_ne_zero hk_pos) hk,
      Submodule.mem_bot] at hxP
    exact absurd hxP hx0

/-- Negating the orientation `deg ↦ -deg` on `TruncPoly K d` preserves Poincaré duality. -/
theorem satisfiesPoincareDuality_neg_truncPoly (d : ℕ) :
    SatisfiesPoincareDuality (truncPolyPiece K d) d (-truncPolyDeg K d) := by
  intro k hk
  have hneg : poincarePairing (truncPolyPiece K d) d (-truncPolyDeg K d) k hk =
      -poincarePairing (truncPolyPiece K d) d (truncPolyDeg K d) k hk := by ext x y; rfl
  rw [hneg]
  exact ⟨fun x y h ↦ (satisfiesPoincareDuality_truncPoly K d k hk).1 (neg_inj.mp h),
    fun φ ↦ by
      obtain ⟨x, hx⟩ := (satisfiesPoincareDuality_truncPoly K d k hk).2 (-φ)
      exact ⟨x, by simp [hx]⟩⟩

/-- **Non-Kähler Orientation Separation**: at `d = 2`, negating `truncPolyDeg K 2` preserves
Poincaré duality and Hard Lefschetz while violating the degree-`0` Hodge–Riemann relation. -/
theorem not_satisfiesHodgeRiemann_neg_truncPoly_two [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ SatisfiesHodgeRiemann (truncPolyPiece K 2) 2 (-truncPolyDeg K 2)
      (truncPolyClass_mem_one K 2) := by
  intro hHR
  have hvan : truncPolyPiece K 2 (2 + 1) = ⊥ := truncPolyPiece_eq_bot_of_gt K 2 (by omega)
  have hone : (1 : TruncPoly K 2) ≠ 0 := fun h0 ↦ one_ne_zero (α := K) <| by
    have hc := congrArg (truncPolyCoeff K 2 0 (by omega)) h0
    rwa [show (1 : TruncPoly K 2) = Ideal.Quotient.mk (truncPolyIdeal K 2) 1 from rfl,
      truncPolyCoeff_mk, (AddMonoidAlgebra.coeff_one_zero (M := ℕ)), map_zero] at hc
  have hpos := deg_pow_pos_of_satisfiesHodgeRiemann (truncPolyPiece K 2) 2 hvan hone hHR
  rw [LinearMap.neg_apply, truncPolyDeg_pow] at hpos; linarith

/-- `(TruncPoly K 2, 2, -truncPolyDeg K 2, truncPolyClass K 2)` does not satisfy the Kähler package
even though it satisfies Poincaré duality and Hard Lefschetz. -/
theorem not_satisfiesKahlerPackage_neg_truncPoly_two [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ SatisfiesKahlerPackage (truncPolyPiece K 2) 2 (-truncPolyDeg K 2)
      (truncPolyClass_mem_one K 2) :=
  fun hKP ↦ not_satisfiesHodgeRiemann_neg_truncPoly_two K hKP.2.2

/-- Positive and negative witnesses on `ℚ` separating `SatisfiesPoincareDuality`,
`SatisfiesHardLefschetz`, `SatisfiesHodgeRiemann`, and `SatisfiesKahlerPackage`. -/
theorem exists_rat_kahler_and_not_kahler_witnesses :
    (SatisfiesKahlerPackage (truncPolyPiece ℚ 2) 2 (truncPolyDeg ℚ 2)
      (truncPolyClass_mem_one ℚ 2)) ∧
    (SatisfiesPoincareDuality (truncPolyPiece ℚ 2) 2 (-truncPolyDeg ℚ 2) ∧
      SatisfiesHardLefschetz (truncPolyPiece ℚ 2) 2 (truncPolyClass_mem_one ℚ 2) ∧
      ¬ SatisfiesHodgeRiemann (truncPolyPiece ℚ 2) 2 (-truncPolyDeg ℚ 2)
        (truncPolyClass_mem_one ℚ 2) ∧
      ¬ SatisfiesKahlerPackage (truncPolyPiece ℚ 2) 2 (-truncPolyDeg ℚ 2)
        (truncPolyClass_mem_one ℚ 2)) ∧
    (¬ SatisfiesPoincareDuality (truncPolyPiece ℚ 2) 2 0) ∧
    (¬ SatisfiesHardLefschetz (truncPolyPiece ℚ 2) 2 (truncPolyPiece ℚ 2 1).zero_mem) := by
  refine ⟨satisfiesKahlerPackage_truncPoly ℚ 2,
    ⟨satisfiesPoincareDuality_neg_truncPoly ℚ 2, satisfiesHardLefschetz_truncPoly ℚ 2,
      not_satisfiesHodgeRiemann_neg_truncPoly_two ℚ,
      not_satisfiesKahlerPackage_neg_truncPoly_two ℚ⟩, ?_, ?_⟩
  · intro hPD0
    let φ : Module.Dual ℚ (truncPolyPiece ℚ 2 2) := truncPolyDeg ℚ 2
    obtain ⟨x, hx⟩ := (hPD0 0 (by omega)).2 φ
    have hval := LinearMap.congr_fun hx ⟨truncPolyClass ℚ 2 ^ 2,
      pow_mem_of_mem_one (truncPolyPiece ℚ 2) (truncPolyClass_mem_one ℚ 2) 2⟩
    simp only [poincarePairing_apply, φ, truncPolyDeg_pow] at hval
    exact zero_ne_one hval
  · intro hHL0
    obtain ⟨x, hx⟩ := (hHL0 0 (by omega)).2 ⟨truncPolyClass ℚ 2 ^ 2,
      pow_mem_of_mem_one (truncPolyPiece ℚ 2) (truncPolyClass_mem_one ℚ 2) 2⟩
    have hval : ((lefschetzMap (truncPolyPiece ℚ 2) 2 (truncPolyPiece ℚ 2 1).zero_mem 0
        (by omega) x : truncPolyPiece ℚ 2 2) : TruncPoly ℚ 2) =
        truncPolyClass ℚ 2 ^ 2 := congrArg Subtype.val hx
    rw [coe_lefschetzMap_apply, zero_pow (by omega), zero_mul] at hval
    have hc := congrArg (truncPolyCoeff ℚ 2 2 le_rfl) hval
    have hc_rhs : truncPolyCoeff ℚ 2 2 le_rfl (truncPolyClass ℚ 2 ^ 2) = 1 := truncPolyDeg_pow ℚ 2
    rw [map_zero, hc_rhs] at hc
    exact zero_ne_one hc

end TruncatedPolynomialModel
end GradedAlgebra
