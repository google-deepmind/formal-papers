/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import PaperLib.Computability.Complexity.RankOneCS

import Mathlib.Algebra.BigOperators.Field

/-!
# Pairing-Based Groth16 Zero-Knowledge Arguments over QAP and R1CS

Formalizes the Groth16 non-interactive zero-knowledge argument over
`Computability.QuadraticArithProgram` and `Computability.RankOneCS` under standard Lean axioms:
non-degenerate `F`-bilinear pairings (`Computability.BilinearPairing`), setup trapdoors and
group-only common reference strings (`Computability.Groth16Trapdoor`, `Computability.Groth16CRS`,
`Computability.groth16Setup`), honest proving and single-equation pairing verification
(`Computability.Groth16Proof`, `Computability.groth16Prove`, `Computability.groth16Verify`),
zero-knowledge simulation (`Computability.groth16Simulate`, `Computability.groth16RandEquiv`),
algebraic-group-model provers (`Computability.Groth16AlgProver`), quantitative finite-field
knowledge and language soundness, witness extraction, and concrete `ZMod 5` and `ZMod 17`
benchmarks.

## Main definitions

- `Computability.BilinearPairing`, `Computability.BilinearPairing.self`: non-degenerate
  `F`-bilinear pairing settings and the canonical self-pairing on any field `F`.
- `Computability.Groth16Trapdoor`, `Computability.Groth16Trapdoor.Valid`,
  `Computability.Groth16CRS`, `Computability.Groth16Proof`: Groth16 setup trapdoors, validity,
  group-only common reference strings, and 3-element proofs `(a₁, b₂, c₁)`.
- `Computability.QuadraticArithProgram.wireEval`, `Computability.QuadraticArithProgram.pubEval`,
  `Computability.groth16PubAcc`, `Computability.groth16Setup`, `Computability.groth16Prove`,
  `Computability.groth16Verify`: wire evaluations, CRS generation, honest proving, and
  single-equation pairing verification.
- `Computability.groth16Simulate`, `Computability.groth16RandEquiv`: witness-free trapdoor
  simulation and the affine randomness bijection on `F × F`.
- `Computability.Groth16G1Comb`, `Computability.Groth16G2Comb`, `Computability.Groth16AlgProver`,
  `Computability.Groth16AlgProver.eval`, `Computability.Groth16AlgProver.extractedWitness`,
  `Computability.Groth16AlgProver.hPoly`, `Computability.Groth16AlgProver.honest`: algebraic-group
  prover representations and canonical witness extraction.

## Main results

- `Computability.groth16Verify_groth16Simulate`, `Computability.groth16Prove_eq_groth16Simulate`,
  `Computability.range_groth16Prove_eq_range_simulate`,
  `Computability.natCard_groth16Prove_eq_simulate`,
  `Computability.natCard_groth16Prove_eq_of_witnesses`: perfect zero-knowledge and
  witness-indistinguishability.
- `Computability.groth16Verify_groth16Prove`,
  `Computability.RankOneCS.exists_groth16Proof_of_satisfies`: perfect completeness over any QAP and
  any compiled `RankOneCS`.
- `Computability.Groth16Trapdoor.natCard_valid`,
  `Computability.Groth16AlgProver.natCard_verify_le_of_not_satisfies`,
  `Computability.Groth16AlgProver.natCard_verify_le_of_notMem_language`,
  `Computability.Groth16AlgProver.satisfies_extractedWitness_of_forall_valid`,
  `Computability.Groth16AlgProver.satisfies_extractedWitness_of_infinite`: quantitative finite-field
  knowledge/language soundness bounds and exact witness extraction over sufficiently large finite
  fields and all infinite fields.
- `Computability.nonZeroQuadResCS_exists_groth16Proof`,
  `Computability.quadResCS17_exists_groth16Proof_four`,
  `Computability.quadResCS17_soundness_gap_three`,
  `Computability.quadResCS17_exists_valid_trapdoor_reject_three`: concrete finite-field benchmarks
  over `ZMod 5` and `ZMod 17`.

## References

- J. Groth, *On the Size of Pairing-Based Non-interactive Arguments*, Advances in Cryptology –
  EUROCRYPT 2016, LNCS 9666, pp. 305–326, Springer, 2016,
  doi:10.1007/978-3-662-49896-5_11, Zbl 1369.94539.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN 978-0-521-42426-4, Zbl 1193.68112.
* Sriram Nagaraj, *Joint Lyapunov Certificates for K-Agent Generative AI Governance: Stochastic
  Stability, Emergent Ensemble Risk, and Zero-Knowledge Governance Attestation*,
  arXiv:2608.09087 (2026) (source licensed under CC BY 4.0).

## Tags

Groth16, zero-knowledge, zk-SNARK, bilinear pairing, QAP, R1CS, algebraic group model
-/

public section

universe u v₁ v₂ v₃

namespace Computability

open scoped Matrix

/-! ### Section 1: Non-Degenerate Bilinear Pairing Groups -/

/-- A non-degenerate `F`-bilinear pairing over `F`-vector group carriers `(G₁, G₂, Gₜ)`. -/
@[ext] structure BilinearPairing (F : Type u) [Field F] (G₁ : Type v₁) (G₂ : Type v₂)
    (Gₜ : Type v₃) [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] where
  /-- Distinguished generator of `G₁`. -/
  g₁ : G₁
  /-- Distinguished generator of `G₂`. -/
  g₂ : G₂
  /-- `F`-bilinear pairing homomorphism `G₁ →ₗ[F] G₂ →ₗ[F] Gₜ`. -/
  pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ
  /-- Faithfulness of scalar multiples of `pair g₁ g₂`. -/
  smul_pair_gen_eq_zero : ∀ c : F, c • pair g₁ g₂ = 0 → c = 0

namespace BilinearPairing

section

variable {F : Type u} [Field F] {G₁ : Type v₁} {G₂ : Type v₂} {Gₜ : Type v₃}
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ]
  (bp : BilinearPairing F G₁ G₂ Gₜ)

/-- Pairing scalar multiples of the distinguished generators multiplies the scalars in `Gₜ`. -/
@[grind =] theorem pair_smul_gen (a b : F) :
    bp.pair (a • bp.g₁) (b • bp.g₂) = (a * b) • bp.pair bp.g₁ bp.g₂ := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

/-- A scalar multiple of `bp.pair bp.g₁ bp.g₂` vanishes iff the scalar is zero. -/
@[grind =] theorem smul_pair_gen_eq_zero_iff (c : F) : c • bp.pair bp.g₁ bp.g₂ = 0 ↔ c = 0 :=
  ⟨bp.smul_pair_gen_eq_zero c, fun h ↦ by simp [h]⟩

/-- The target generator `bp.pair bp.g₁ bp.g₂` is nonzero. -/
@[simp] theorem pair_gen_ne_zero : bp.pair bp.g₁ bp.g₂ ≠ 0 :=
  fun h ↦ one_ne_zero (bp.smul_pair_gen_eq_zero 1 (by simp [h]))

/-- Scalar multiplication on the target generator `bp.pair bp.g₁ bp.g₂` is injective. -/
theorem smul_pair_gen_injective : Function.Injective (fun c : F ↦ c • bp.pair bp.g₁ bp.g₂) :=
  fun a b hab ↦ sub_eq_zero.mp
    (bp.smul_pair_gen_eq_zero (a - b) (by rw [sub_smul, sub_eq_zero]; exact hab))

/-- Equality of scalar multiples of the target generator reduces to scalar equality. -/
@[grind =] theorem smul_pair_gen_inj {a b : F} :
    a • bp.pair bp.g₁ bp.g₂ = b • bp.pair bp.g₁ bp.g₂ ↔ a = b :=
  bp.smul_pair_gen_injective.eq_iff

/-- Scalar multiplication on the `G₁` generator `bp.g₁` is injective. -/
theorem smul_g₁_injective : Function.Injective (fun c : F ↦ c • bp.g₁) := fun _ _ hab ↦
  bp.smul_pair_gen_injective (by simpa using congrArg (fun z ↦ bp.pair z bp.g₂) hab)

/-- Scalar multiplication on the `G₂` generator `bp.g₂` is injective. -/
theorem smul_g₂_injective : Function.Injective (fun c : F ↦ c • bp.g₂) := fun _ _ hab ↦
  bp.smul_pair_gen_injective (by simpa using congrArg (fun z ↦ bp.pair bp.g₁ z) hab)

end

/-- Canonical self-pairing on any field `F` via field multiplication with unit generators. -/
def self (F : Type u) [Field F] : BilinearPairing F F F F :=
  ⟨1, 1, LinearMap.mul F F, fun _ hc ↦ by simpa using hc⟩

@[simp, grind =] theorem self_g₁ (F : Type u) [Field F] : (self F).g₁ = 1 := by rfl

@[simp, grind =] theorem self_g₂ (F : Type u) [Field F] : (self F).g₂ = 1 := by rfl

@[simp, grind =] theorem self_pair_apply (F : Type u) [Field F] (a b : F) :
    (self F).pair a b = a * b := by rfl

end BilinearPairing

/-! ### Section 2: Groth16 Trapdoor, CRS, Prover, Verifier, Completeness & Zero-Knowledge -/

/-- Setup trapdoor scalars `(α, β, γ, δ, τ)` for Groth16 over a field `F`. -/
@[ext] structure Groth16Trapdoor (F : Type u) where
  /-- Left shift scalar `α`. -/
  α : F
  /-- Right shift scalar `β`. -/
  β : F
  /-- Public-input separator scalar `γ`. -/
  γ : F
  /-- Private-witness separator scalar `δ`. -/
  δ : F
  /-- Secret polynomial evaluation point `τ`. -/
  τ : F

namespace Groth16Trapdoor

section

variable {F : Type u} [Field F] {m nPub nWit : ℕ}

/-- Trapdoor validity requiring `γ ≠ 0`, `δ ≠ 0`, and `τ` outside all domain nodes `qap.pts q`. -/
def Valid (td : Groth16Trapdoor F) (qap : QuadraticArithProgram F m nPub nWit) : Prop :=
  td.γ ≠ 0 ∧ td.δ ≠ 0 ∧ ∀ q : Fin m, td.τ ≠ qap.pts q

theorem valid_def (td : Groth16Trapdoor F) (qap : QuadraticArithProgram F m nPub nWit) :
    td.Valid qap = (td.γ ≠ 0 ∧ td.δ ≠ 0 ∧ ∀ q : Fin m, td.τ ≠ qap.pts q) := by rfl

@[simp, grind =] theorem valid_iff {td : Groth16Trapdoor F}
    {qap : QuadraticArithProgram F m nPub nWit} :
    td.Valid qap ↔ td.γ ≠ 0 ∧ td.δ ≠ 0 ∧ ∀ q : Fin m, td.τ ≠ qap.pts q := by rfl

/-- For a valid trapdoor, the QAP vanishing polynomial does not vanish at `td.τ`. -/
theorem Valid.eval_vanishingPoly_ne_zero {td : Groth16Trapdoor F}
    {qap : QuadraticArithProgram F m nPub nWit} (h : td.Valid qap) :
    qap.vanishingPoly.eval td.τ ≠ 0 :=
  qap.eval_vanishingPoly_ne_zero_of_forall_ne h.2.2

end

end Groth16Trapdoor

namespace QuadraticArithProgram

section

variable {F : Type u} [Field F] {m nPub nWit : ℕ} (qap : QuadraticArithProgram F m nPub nWit)
  (td : Groth16Trapdoor F)

/-- Combined wire polynomial `β * u_k(τ) + α * v_k(τ) + w_k(τ)` at trapdoor `td`. -/
noncomputable def wireEval (k : Fin (1 + nPub + nWit)) : F :=
  td.β * (qap.uPoly k).eval td.τ + td.α * (qap.vPoly k).eval td.τ + (qap.wPoly k).eval td.τ

@[simp, grind =] theorem wireEval_apply (k : Fin (1 + nPub + nWit)) :
    qap.wireEval td k = td.β * (qap.uPoly k).eval td.τ + td.α * (qap.vPoly k).eval td.τ +
      (qap.wPoly k).eval td.τ := by rfl

/-- Public-input wire combination `wireEval td 0 + ∑ i, x i * wireEval td (pubIdx i)`. -/
noncomputable def pubEval (x : Fin nPub → F) : F :=
  qap.wireEval td 0 + ∑ i : Fin nPub, x i * qap.wireEval td (RankOneCS.pubIdx i)

@[simp, grind =] theorem pubEval_apply (x : Fin nPub → F) :
    qap.pubEval td x =
      qap.wireEval td 0 + ∑ i : Fin nPub, x i * qap.wireEval td (RankOneCS.pubIdx i) := by rfl

end

end QuadraticArithProgram

/-- Group-only common reference string for Groth16 over `(G₁, G₂)`. -/
@[ext] structure Groth16CRS (G₁ : Type v₁) (G₂ : Type v₂) (m nPub nWit : ℕ) where
  /-- Encoded left shift `[α]₁`. -/
  α₁ : G₁
  /-- Encoded right shift `[β]₁` in `G₁`. -/
  β₁ : G₁
  /-- Encoded right shift `[β]₂` in `G₂`. -/
  β₂ : G₂
  /-- Encoded public-input divisor `[γ]₂` in `G₂`. -/
  γ₂ : G₂
  /-- Encoded witness divisor `[δ]₁` in `G₁`. -/
  δ₁ : G₁
  /-- Encoded witness divisor `[δ]₂` in `G₂`. -/
  δ₂ : G₂
  /-- Constant-wire verification key element in `G₁`. -/
  icConst : G₁
  /-- Public-wire verification key elements indexed by `Fin nPub`. -/
  icPub : Fin nPub → G₁
  /-- Left wire evaluations `[u_k(τ)]₁` in `G₁`. -/
  uTau₁ : Fin (1 + nPub + nWit) → G₁
  /-- Right wire evaluations `[v_k(τ)]₁` in `G₁`. -/
  vTau₁ : Fin (1 + nPub + nWit) → G₁
  /-- Right wire evaluations `[v_k(τ)]₂` in `G₂`. -/
  vTau₂ : Fin (1 + nPub + nWit) → G₂
  /-- Private-witness proving key elements indexed by `Fin nWit`. -/
  witL₁ : Fin nWit → G₁
  /-- Quotient-monomial proving key elements `[(τ^i * t(τ)) / δ]₁`. -/
  hTau₁ : Fin m → G₁

/-- A Groth16 proof consisting of two `G₁` elements and one `G₂` element `(a₁, b₂, c₁)`. -/
@[ext] structure Groth16Proof (G₁ : Type v₁) (G₂ : Type v₂) where
  /-- Masked left wire commitment in `G₁`. -/
  a₁ : G₁
  /-- Masked right wire commitment in `G₂`. -/
  b₂ : G₂
  /-- Witness and quotient consistency commitment in `G₁`. -/
  c₁ : G₁

section PubAcc

variable {F : Type u} [Field F] {G₁ : Type v₁} {G₂ : Type v₂}
  [AddCommGroup G₁] [Module F G₁] {m nPub nWit : ℕ} (crs : Groth16CRS G₁ G₂ m nPub nWit)

/-- Verifier's public-input accumulator `icConst + ∑ i, x i • icPub i` in `G₁`. -/
def groth16PubAcc (x : Fin nPub → F) : G₁ :=
  crs.icConst + ∑ i : Fin nPub, x i • crs.icPub i

theorem groth16PubAcc_def :
    groth16PubAcc crs = fun x : Fin nPub → F ↦ crs.icConst + ∑ i, x i • crs.icPub i := by rfl

@[simp, grind =] theorem groth16PubAcc_apply (x : Fin nPub → F) :
    groth16PubAcc crs x = crs.icConst + ∑ i : Fin nPub, x i • crs.icPub i := by rfl

end PubAcc

section RandEquiv

variable {F : Type u} [Field F] {m nPub nWit : ℕ} (qap : QuadraticArithProgram F m nPub nWit)
  (td : Groth16Trapdoor F)

/-- Affine randomness bijection on `F × F` mapping honest blinding scalars `(r, s)` to simulator
exponents `(α + A_{x, w}(τ) + r * δ, β + B_{x, w}(τ) + s * δ)` when `td.δ ≠ 0`. -/
noncomputable def groth16RandEquiv (hδ : td.δ ≠ 0) (x : Fin nPub → F) (w : Fin nWit → F) :
    F × F ≃ F × F where
  toFun rs :=
    (td.α + (qap.aPoly x w).eval td.τ + rs.1 * td.δ,
     td.β + (qap.bPoly x w).eval td.τ + rs.2 * td.δ)
  invFun uv :=
    ((uv.1 - td.α - (qap.aPoly x w).eval td.τ) / td.δ,
     (uv.2 - td.β - (qap.bPoly x w).eval td.τ) / td.δ)
  left_inv rs := by
    ext <;> dsimp <;> field_simp [hδ] <;> ring
  right_inv uv := by
    ext <;> dsimp <;> rw [div_mul_cancel₀ _ hδ] <;> ring

@[simp, grind =] theorem groth16RandEquiv_apply (hδ : td.δ ≠ 0) (x : Fin nPub → F)
    (w : Fin nWit → F) (rs : F × F) :
    groth16RandEquiv qap td hδ x w rs =
      (td.α + (qap.aPoly x w).eval td.τ + rs.1 * td.δ,
        td.β + (qap.bPoly x w).eval td.τ + rs.2 * td.δ) := by rfl

@[simp, grind =] theorem groth16RandEquiv_symm_apply (hδ : td.δ ≠ 0) (x : Fin nPub → F)
    (w : Fin nWit → F) (uv : F × F) :
    (groth16RandEquiv qap td hδ x w).symm uv =
      ((uv.1 - td.α - (qap.aPoly x w).eval td.τ) / td.δ,
        (uv.2 - td.β - (qap.bPoly x w).eval td.τ) / td.δ) := by rfl

private lemma pubEval_add_wit_eq (x : Fin nPub → F) (w : Fin nWit → F) :
    qap.pubEval td x + (∑ j : Fin nWit, w j * qap.wireEval td (RankOneCS.witIdx j)) =
      td.β * (qap.aPoly x w).eval td.τ + td.α * (qap.bPoly x w).eval td.τ +
        (qap.cPoly x w).eval td.τ := by
  have hsum := RankOneCS.sum_univ_eq (nPub := nPub) (nWit := nWit)
    (fun k ↦ RankOneCS.fullVec x w k * qap.wireEval td k)
  simp only [RankOneCS.fullVec_zero, one_mul, RankOneCS.fullVec_pubIdx,
    RankOneCS.fullVec_witIdx] at hsum
  rw [qap.pubEval_apply, ← hsum, qap.eval_aPoly, qap.eval_bPoly, qap.eval_cPoly, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [qap.wireEval_apply]; ring

end RandEquiv

section ProveDefs

variable {F : Type u} [Field F] {G₁ : Type v₁} {G₂ : Type v₂}
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂] {m nPub nWit : ℕ}
  (crs : Groth16CRS G₁ G₂ m nPub nWit) (x : Fin nPub → F) (w : Fin nWit → F)
  (h : Polynomial F) (r s : F)

/-- Honest Groth16 prover computing `(a₁, b₂, c₁)` from `crs` and `(x, w, h, r, s)`. -/
noncomputable def groth16Prove : Groth16Proof G₁ G₂ :=
  let a₁ := crs.α₁ + (∑ k, RankOneCS.fullVec x w k • crs.uTau₁ k) + r • crs.δ₁
  let b₁ := crs.β₁ + (∑ k, RankOneCS.fullVec x w k • crs.vTau₁ k) + s • crs.δ₁
  ⟨a₁, crs.β₂ + (∑ k, RankOneCS.fullVec x w k • crs.vTau₂ k) + s • crs.δ₂,
    (∑ j, w j • crs.witL₁ j) + (∑ i, h.coeff i.val • crs.hTau₁ i) +
      s • a₁ + r • b₁ - (r * s) • crs.δ₁⟩

@[simp, grind =] theorem groth16Prove_a₁ :
    (groth16Prove crs x w h r s).a₁ =
      crs.α₁ + (∑ k, RankOneCS.fullVec x w k • crs.uTau₁ k) + r • crs.δ₁ := by rfl

@[simp, grind =] theorem groth16Prove_b₂ :
    (groth16Prove crs x w h r s).b₂ =
      crs.β₂ + (∑ k, RankOneCS.fullVec x w k • crs.vTau₂ k) + s • crs.δ₂ := by rfl

@[simp, grind =] theorem groth16Prove_c₁ :
    (groth16Prove crs x w h r s).c₁ =
      (∑ j, w j • crs.witL₁ j) + (∑ i, h.coeff i.val • crs.hTau₁ i) +
        s • (crs.α₁ + (∑ k, RankOneCS.fullVec x w k • crs.uTau₁ k) + r • crs.δ₁) +
        r • (crs.β₁ + (∑ k, RankOneCS.fullVec x w k • crs.vTau₁ k) + s • crs.δ₁) -
        (r * s) • crs.δ₁ := by rfl

end ProveDefs

section ProtocolAndZK

variable {F : Type u} [Field F] {G₁ : Type v₁} {G₂ : Type v₂} {Gₜ : Type v₃}
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] {m nPub nWit : ℕ}

/-- Generates the Groth16 common reference string from `(bp, qap, td)`. -/
noncomputable def groth16Setup (bp : BilinearPairing F G₁ G₂ Gₜ)
    (qap : QuadraticArithProgram F m nPub nWit) (td : Groth16Trapdoor F) :
    Groth16CRS G₁ G₂ m nPub nWit :=
  ⟨td.α • bp.g₁, td.β • bp.g₁, td.β • bp.g₂, td.γ • bp.g₂, td.δ • bp.g₁, td.δ • bp.g₂,
    (qap.wireEval td 0 / td.γ) • bp.g₁,
    fun i ↦ (qap.wireEval td (RankOneCS.pubIdx i) / td.γ) • bp.g₁,
    fun k ↦ (qap.uPoly k).eval td.τ • bp.g₁, fun k ↦ (qap.vPoly k).eval td.τ • bp.g₁,
    fun k ↦ (qap.vPoly k).eval td.τ • bp.g₂,
    fun j ↦ (qap.wireEval td (RankOneCS.witIdx j) / td.δ) • bp.g₁,
    fun i ↦ ((td.τ ^ i.val * qap.vanishingPoly.eval td.τ) / td.δ) • bp.g₁⟩

/-- Single-equation Groth16 pairing verification predicate. -/
def groth16Verify (bp : BilinearPairing F G₁ G₂ Gₜ) (crs : Groth16CRS G₁ G₂ m nPub nWit)
    (x : Fin nPub → F) (π : Groth16Proof G₁ G₂) : Prop :=
  bp.pair π.a₁ π.b₂ =
    bp.pair crs.α₁ crs.β₂ + bp.pair (groth16PubAcc crs x) crs.γ₂ + bp.pair π.c₁ crs.δ₂

theorem groth16Verify_def (bp : BilinearPairing F G₁ G₂ Gₜ) (crs : Groth16CRS G₁ G₂ m nPub nWit)
    (x : Fin nPub → F) (π : Groth16Proof G₁ G₂) :
    groth16Verify bp crs x π =
      (bp.pair π.a₁ π.b₂ =
        bp.pair crs.α₁ crs.β₂ + bp.pair (groth16PubAcc crs x) crs.γ₂ +
          bp.pair π.c₁ crs.δ₂) := by rfl

@[simp, grind =] theorem groth16Verify_iff {bp : BilinearPairing F G₁ G₂ Gₜ}
    {crs : Groth16CRS G₁ G₂ m nPub nWit} {x : Fin nPub → F} {π : Groth16Proof G₁ G₂} :
    groth16Verify bp crs x π ↔
      bp.pair π.a₁ π.b₂ =
        bp.pair crs.α₁ crs.β₂ + bp.pair (groth16PubAcc crs x) crs.γ₂ +
          bp.pair π.c₁ crs.δ₂ := by rfl

section WithSetup

variable (bp : BilinearPairing F G₁ G₂ Gₜ) (qap : QuadraticArithProgram F m nPub nWit)
  (td : Groth16Trapdoor F)

private lemma groth16PubAcc_setup (x : Fin nPub → F) :
    groth16PubAcc (groth16Setup bp qap td) x = (qap.pubEval td x / td.γ) • bp.g₁ := by
  simp only [groth16PubAcc_apply, groth16Setup, smul_smul, mul_div_assoc', ← Finset.sum_smul,
    ← Finset.sum_div, ← add_smul, ← add_div, qap.pubEval_apply]

/-- Trapdoor zero-knowledge simulator producing Groth16 proofs without any private witness `w`. -/
noncomputable def groth16Simulate (x : Fin nPub → F) (u v : F) : Groth16Proof G₁ G₂ :=
  ⟨u • bp.g₁, v • bp.g₂, ((u * v - td.α * td.β - qap.pubEval td x) / td.δ) • bp.g₁⟩

@[simp, grind =] theorem groth16Simulate_a₁ (x : Fin nPub → F) (u v : F) :
    (groth16Simulate bp qap td x u v).a₁ = u • bp.g₁ := by rfl

@[simp, grind =] theorem groth16Simulate_b₂ (x : Fin nPub → F) (u v : F) :
    (groth16Simulate bp qap td x u v).b₂ = v • bp.g₂ := by rfl

@[simp, grind =] theorem groth16Simulate_c₁ (x : Fin nPub → F) (u v : F) :
    (groth16Simulate bp qap td x u v).c₁ =
      ((u * v - td.α * td.β - qap.pubEval td x) / td.δ) • bp.g₁ := by rfl

/-- The trapdoor simulator is injective in its exponent pair `(u, v)`. -/
theorem groth16Simulate_injective (x : Fin nPub → F) :
    Function.Injective (fun uv : F × F ↦ groth16Simulate bp qap td x uv.1 uv.2) := by
  intro uv₁ uv₂ h
  ext
  · exact bp.smul_g₁_injective (by simpa using congrArg Groth16Proof.a₁ h)
  · exact bp.smul_g₂_injective (by simpa using congrArg Groth16Proof.b₂ h)

/-- Simulated Groth16 proofs verify whenever `td.γ ≠ 0` and `td.δ ≠ 0`. -/
theorem groth16Verify_groth16Simulate (hγ : td.γ ≠ 0) (hδ : td.δ ≠ 0) (x : Fin nPub → F)
    (u v : F) :
    groth16Verify bp (groth16Setup bp qap td) x (groth16Simulate bp qap td x u v) := by
  rw [groth16Verify_iff, groth16PubAcc_setup]
  simp only [groth16Simulate_a₁, groth16Simulate_b₂, groth16Simulate_c₁, groth16Setup,
    bp.pair_smul_gen, ← add_smul, bp.smul_pair_gen_inj]
  rw [div_mul_cancel₀ _ hγ, div_mul_cancel₀ _ hδ]
  ring

/-- Honest Groth16 proving equals trapdoor simulation composed with `groth16RandEquiv`. -/
theorem groth16Prove_eq_groth16Simulate (hδ : td.δ ≠ 0) (x : Fin nPub → F) (w : Fin nWit → F)
    (h : Polynomial F) (rs : F × F) (hdeg : ∀ i ∈ h.support, i < m)
    (htarg : qap.targetPoly x w = h * qap.vanishingPoly) :
    groth16Prove (groth16Setup bp qap td) x w h rs.1 rs.2 =
      groth16Simulate bp qap td x (groth16RandEquiv qap td hδ x w rs).1
        (groth16RandEquiv qap td hδ x w rs).2 := by
  have heval := congrArg (Polynomial.eval td.τ) htarg
  rw [qap.eval_targetPoly, Polynomial.eval_mul] at heval
  have hpub := pubEval_add_wit_eq qap td x w
  have hh : h.eval td.τ = ∑ i : Fin m, h.coeff i.val * td.τ ^ i.val := by
    by_cases hh0 : h = 0
    · simp [hh0]
    · rw [Polynomial.eval_eq_sum_range'
        (hdeg h.natDegree (Polynomial.natDegree_mem_support_of_ne_zero hh0)) td.τ,
        ← Fin.sum_univ_eq_sum_range]
  ext <;> simp only [groth16Prove_a₁, groth16Prove_b₂, groth16Prove_c₁, groth16Simulate_a₁,
    groth16Simulate_b₂, groth16Simulate_c₁, groth16RandEquiv_apply, groth16Setup, smul_smul,
    mul_div_assoc', ← Finset.sum_smul, ← Finset.sum_div, ← qap.eval_aPoly, ← qap.eval_bPoly,
    ← add_smul, ← sub_smul, ← mul_assoc, ← Finset.sum_mul, ← hh]
  congr 1
  apply mul_right_cancel₀ hδ
  simp only [add_mul, sub_mul, div_mul_cancel₀ _ hδ]
  linear_combination hpub - heval

/-- Perfect completeness of Groth16 over any quadratic arithmetic program. -/
theorem groth16Verify_groth16Prove (htd : td.Valid qap) (x : Fin nPub → F) (w : Fin nWit → F)
    (h : Polynomial F) (hdeg : ∀ i ∈ h.support, i < m)
    (htarg : qap.targetPoly x w = h * qap.vanishingPoly) (r s : F) :
    groth16Verify bp (groth16Setup bp qap td) x
      (groth16Prove (groth16Setup bp qap td) x w h r s) := by
  rw [groth16Prove_eq_groth16Simulate bp qap td htd.2.1 x w h (r, s) hdeg htarg]
  exact groth16Verify_groth16Simulate bp qap td htd.1 htd.2.1 x _ _

private lemma groth16Prove_comp_eq (hδ : td.δ ≠ 0) (x : Fin nPub → F) (w : Fin nWit → F)
    (h : Polynomial F) (hdeg : ∀ i ∈ h.support, i < m)
    (htarg : qap.targetPoly x w = h * qap.vanishingPoly) :
    (fun rs : F × F ↦ groth16Prove (groth16Setup bp qap td) x w h rs.1 rs.2) =
      (fun uv : F × F ↦ groth16Simulate bp qap td x uv.1 uv.2) ∘
        groth16RandEquiv qap td hδ x w :=
  funext fun rs ↦ groth16Prove_eq_groth16Simulate bp qap td hδ x w h rs hdeg htarg

/-- Honest proof generation is injective in the blinding scalar pair `(r, s)`. -/
theorem groth16Prove_injective (hδ : td.δ ≠ 0) (x : Fin nPub → F) (w : Fin nWit → F)
    (h : Polynomial F) (hdeg : ∀ i ∈ h.support, i < m)
    (htarg : qap.targetPoly x w = h * qap.vanishingPoly) :
    Function.Injective
      (fun rs : F × F ↦ groth16Prove (groth16Setup bp qap td) x w h rs.1 rs.2) := by
  rw [groth16Prove_comp_eq bp qap td hδ x w h hdeg htarg]
  exact (groth16Simulate_injective bp qap td x).comp (groth16RandEquiv qap td hδ x w).injective

/-- The set of honest Groth16 proofs equals the witness-free range of `groth16Simulate`. -/
theorem range_groth16Prove_eq_range_simulate (hδ : td.δ ≠ 0) (x : Fin nPub → F) (w : Fin nWit → F)
    (h : Polynomial F) (hdeg : ∀ i ∈ h.support, i < m)
    (htarg : qap.targetPoly x w = h * qap.vanishingPoly) :
    Set.range (fun rs : F × F ↦ groth16Prove (groth16Setup bp qap td) x w h rs.1 rs.2) =
      Set.range (fun uv : F × F ↦ groth16Simulate bp qap td x uv.1 uv.2) := by
  rw [groth16Prove_comp_eq bp qap td hδ x w h hdeg htarg,
    (groth16RandEquiv qap td hδ x w).surjective.range_comp]

/-- Perfect zero-knowledge: honest proof generation and witness-free trapdoor simulation have
identical preimage cardinalities for every proof predicate `P`. -/
theorem natCard_groth16Prove_eq_simulate (hδ : td.δ ≠ 0) (x : Fin nPub → F) (w : Fin nWit → F)
    (h : Polynomial F) (hdeg : ∀ i ∈ h.support, i < m)
    (htarg : qap.targetPoly x w = h * qap.vanishingPoly) (P : Groth16Proof G₁ G₂ → Prop) :
    Nat.card {rs : F × F // P (groth16Prove (groth16Setup bp qap td) x w h rs.1 rs.2)} =
      Nat.card {uv : F × F // P (groth16Simulate bp qap td x uv.1 uv.2)} :=
  Nat.card_congr ((groth16RandEquiv qap td hδ x w).subtypeEquiv fun rs ↦ by
    rw [groth16Prove_eq_groth16Simulate bp qap td hδ x w h rs hdeg htarg])

/-- Perfect witness-indistinguishability across any two valid witness-quotient pairs for `x`. -/
theorem natCard_groth16Prove_eq_of_witnesses (hδ : td.δ ≠ 0) (x : Fin nPub → F)
    {w₁ w₂ : Fin nWit → F} {h₁ h₂ : Polynomial F} (hdeg₁ : ∀ i ∈ h₁.support, i < m)
    (htarg₁ : qap.targetPoly x w₁ = h₁ * qap.vanishingPoly) (hdeg₂ : ∀ i ∈ h₂.support, i < m)
    (htarg₂ : qap.targetPoly x w₂ = h₂ * qap.vanishingPoly) (P : Groth16Proof G₁ G₂ → Prop) :
    Nat.card {rs : F × F // P (groth16Prove (groth16Setup bp qap td) x w₁ h₁ rs.1 rs.2)} =
      Nat.card {rs : F × F // P (groth16Prove (groth16Setup bp qap td) x w₂ h₂ rs.1 rs.2)} :=
  (natCard_groth16Prove_eq_simulate bp qap td hδ x w₁ h₁ hdeg₁ htarg₁ P).trans
    (natCard_groth16Prove_eq_simulate bp qap td hδ x w₂ h₂ hdeg₂ htarg₂ P).symm

end WithSetup

/-- Perfect completeness of Groth16 compiled from any `RankOneCS`. -/
theorem RankOneCS.exists_groth16Proof_of_satisfies (cs : RankOneCS F m nPub nWit)
    (pts : Fin m ↪ F) (bp : BilinearPairing F G₁ G₂ Gₜ) (td : Groth16Trapdoor F)
    (htd : td.Valid (cs.toQAP pts)) {x : Fin nPub → F} {w : Fin nWit → F}
    (hSat : cs.Satisfies x w) :
    ∃ h : Polynomial F, (∀ i ∈ h.support, i < m) ∧ ∀ r s : F,
      groth16Verify bp (groth16Setup bp (cs.toQAP pts) td) x
        (groth16Prove (groth16Setup bp (cs.toQAP pts) td) x w h r s) := by
  rcases (cs.satisfies_iff_exists_quotient pts x w).mp hSat with ⟨h, hsupp, htarg⟩
  have hdeg : ∀ i ∈ h.support, i < m := fun i hi ↦ Nat.lt_of_succ_lt (hsupp i hi)
  exact ⟨h, hdeg, groth16Verify_groth16Prove bp (cs.toQAP pts) td htd x w h hdeg htarg⟩

end ProtocolAndZK

/-! ### Section 3: Algebraic Group Knowledge Soundness & Finite-Field Forgery Bound -/

/-- Explicit `F`-linear combination coefficients over all `G₁` components of a `Groth16CRS`. -/
@[ext] structure Groth16G1Comb (F : Type u) (m nPub nWit : ℕ) where
  /-- Coefficient of `α₁`. -/
  cAlpha : F
  /-- Coefficient of `β₁`. -/
  cBeta : F
  /-- Coefficient of `δ₁`. -/
  cDelta : F
  /-- Coefficient of `icConst`. -/
  cIcConst : F
  /-- Coefficients of `icPub`. -/
  cIcPub : Fin nPub → F
  /-- Coefficients of `uTau₁`. -/
  cU : Fin (1 + nPub + nWit) → F
  /-- Coefficients of `vTau₁`. -/
  cV : Fin (1 + nPub + nWit) → F
  /-- Coefficients of `witL₁`. -/
  cWitL : Fin nWit → F
  /-- Coefficients of `hTau₁`. -/
  cH : Fin m → F

/-- Explicit `F`-linear combination coefficients over all `G₂` components of a `Groth16CRS`. -/
@[ext] structure Groth16G2Comb (F : Type u) (nPub nWit : ℕ) where
  /-- Coefficient of `β₂`. -/
  bBeta : F
  /-- Coefficient of `γ₂`. -/
  bGamma : F
  /-- Coefficient of `δ₂`. -/
  bDelta : F
  /-- Coefficients of `vTau₂`. -/
  bV : Fin (1 + nPub + nWit) → F

/-- Unrestricted algebraic prover representing `(a₁, b₂, c₁)` over `Groth16CRS`. -/
@[ext] structure Groth16AlgProver (F : Type u) (m nPub nWit : ℕ) where
  /-- Linear combination representation of `a₁` in `G₁`. -/
  aComb : Groth16G1Comb F m nPub nWit
  /-- Linear combination representation of `b₂` in `G₂`. -/
  bComb : Groth16G2Comb F nPub nWit
  /-- Linear combination representation of `c₁` in `G₁`. -/
  cComb : Groth16G1Comb F m nPub nWit

/-- Evaluates a `G₁` linear combination on a `Groth16CRS`. -/
def Groth16G1Comb.eval {F : Type u} [Field F] {G₁ : Type v₁} {G₂ : Type v₂}
    [AddCommGroup G₁] [Module F G₁] {m nPub nWit : ℕ}
    (comb : Groth16G1Comb F m nPub nWit) (crs : Groth16CRS G₁ G₂ m nPub nWit) : G₁ :=
  comb.cAlpha • crs.α₁ + comb.cBeta • crs.β₁ + comb.cDelta • crs.δ₁ +
    comb.cIcConst • crs.icConst + (∑ i, comb.cIcPub i • crs.icPub i) +
    (∑ k, comb.cU k • crs.uTau₁ k) + (∑ k, comb.cV k • crs.vTau₁ k) +
    (∑ j, comb.cWitL j • crs.witL₁ j) + ∑ i, comb.cH i • crs.hTau₁ i

/-- Evaluates a `G₂` linear combination on a `Groth16CRS`. -/
def Groth16G2Comb.eval {F : Type u} [Field F] {G₁ : Type v₁} {G₂ : Type v₂}
    [AddCommGroup G₂] [Module F G₂] {m nPub nWit : ℕ}
    (comb : Groth16G2Comb F nPub nWit) (crs : Groth16CRS G₁ G₂ m nPub nWit) : G₂ :=
  comb.bBeta • crs.β₂ + comb.bGamma • crs.γ₂ + comb.bDelta • crs.δ₂ + ∑ k, comb.bV k • crs.vTau₂ k

namespace Groth16AlgProver

section

variable {F : Type u} [Field F] {G₁ : Type v₁} {G₂ : Type v₂}
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂] {m nPub nWit : ℕ}

/-- Evaluates an algebraic prover on `crs` to obtain its output `Groth16Proof`. -/
def eval (prover : Groth16AlgProver F m nPub nWit) (crs : Groth16CRS G₁ G₂ m nPub nWit) :
    Groth16Proof G₁ G₂ :=
  ⟨prover.aComb.eval crs, prover.bComb.eval crs, prover.cComb.eval crs⟩

@[simp, grind =] theorem eval_a₁ (prover : Groth16AlgProver F m nPub nWit)
    (crs : Groth16CRS G₁ G₂ m nPub nWit) :
    (prover.eval crs).a₁ = prover.aComb.eval crs := by rfl

@[simp, grind =] theorem eval_b₂ (prover : Groth16AlgProver F m nPub nWit)
    (crs : Groth16CRS G₁ G₂ m nPub nWit) :
    (prover.eval crs).b₂ = prover.bComb.eval crs := by rfl

@[simp, grind =] theorem eval_c₁ (prover : Groth16AlgProver F m nPub nWit)
    (crs : Groth16CRS G₁ G₂ m nPub nWit) :
    (prover.eval crs).c₁ = prover.cComb.eval crs := by rfl

/-- Canonical witness extractor reading the private-wire `witL₁` coefficients of `cComb`. -/
def extractedWitness {F : Type u} {m nPub nWit : ℕ}
    (prover : Groth16AlgProver F m nPub nWit) : Fin nWit → F :=
  prover.cComb.cWitL

@[simp, grind =] theorem extractedWitness_apply {F : Type u} {m nPub nWit : ℕ}
    (prover : Groth16AlgProver F m nPub nWit) (j : Fin nWit) :
    prover.extractedWitness j = prover.cComb.cWitL j := by rfl

/-- Quotient polynomial extracted from the `hTau₁` coefficients of `cComb`. -/
noncomputable def hPoly (prover : Groth16AlgProver F m nPub nWit) : Polynomial F :=
  ∑ i : Fin m, Polynomial.C (prover.cComb.cH i) * Polynomial.X ^ i.val

/-- Canonical algebraic representation of the honest Groth16 prover `groth16Prove`. -/
noncomputable def honest (x : Fin nPub → F) (w : Fin nWit → F) (h : Polynomial F) (r s : F) :
    Groth16AlgProver F m nPub nWit :=
  ⟨⟨1, 0, r, 0, 0, RankOneCS.fullVec x w, 0, 0, 0⟩, ⟨1, 0, s, RankOneCS.fullVec x w⟩,
    ⟨s, r, r * s, 0, 0, fun k ↦ s * RankOneCS.fullVec x w k,
      fun k ↦ r * RankOneCS.fullVec x w k, w, fun i ↦ h.coeff i.val⟩⟩

/-- Witness extraction on the canonical honest algebraic prover recovers `w`. -/
@[simp, grind =] theorem honest_extractedWitness (x : Fin nPub → F) (w : Fin nWit → F)
    (h : Polynomial F) (r s : F) :
    (honest (m := m) x w h r s).extractedWitness = w := by rfl

/-- Evaluating the canonical honest algebraic prover on `crs` reproduces `groth16Prove`. -/
@[simp, grind =] theorem honest_eval (crs : Groth16CRS G₁ G₂ m nPub nWit) (x : Fin nPub → F)
    (w : Fin nWit → F) (h : Polynomial F) (r s : F) :
    (honest x w h r s).eval crs = groth16Prove crs x w h r s := by
  ext <;> simp only [eval_a₁, eval_b₂, eval_c₁, groth16Prove_a₁, groth16Prove_b₂, groth16Prove_c₁,
    honest, Groth16G1Comb.eval, Groth16G2Comb.eval, one_smul, zero_smul, Pi.zero_apply,
    Finset.sum_const_zero, add_zero, smul_add, Finset.smul_sum, smul_smul]
  · abel
  · abel
  · rw [show (s * r) • crs.δ₁ = (r * s) • crs.δ₁ by rw [mul_comm]]
    abel

end

end Groth16AlgProver

section SoundnessProofs

variable {F : Type u} [Field F] {G₁ : Type v₁} {G₂ : Type v₂} {Gₜ : Type v₃}
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] {m nPub nWit : ℕ}

/-- Exact finite-field count of valid Groth16 trapdoors for any `QuadraticArithProgram`. -/
theorem Groth16Trapdoor.natCard_valid [Fintype F] (qap : QuadraticArithProgram F m nPub nWit) :
    Nat.card {td : Groth16Trapdoor F // td.Valid qap} =
      Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 2 * (Fintype.card F - m) := by
  classical
  let e : {td : Groth16Trapdoor F // td.Valid qap} ≃
      F × F × {γ : F // γ ≠ 0} × {δ : F // δ ≠ 0} × {τ : F // ∀ q : Fin m, τ ≠ qap.pts q} :=
    ⟨fun ⟨td, h⟩ ↦ ⟨td.α, td.β, ⟨td.γ, h.1⟩, ⟨td.δ, h.2.1⟩, ⟨td.τ, h.2.2⟩⟩,
      fun ⟨α, β, γ, δ, τ⟩ ↦ ⟨⟨α, β, γ.val, δ.val, τ.val⟩, ⟨γ.property, δ.property, τ.property⟩⟩,
      fun ⟨⟨_, _, _, _, _⟩, _⟩ ↦ rfl, fun ⟨_, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod]
  have hne : Fintype.card {c : F // c ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl (fun c : F ↦ c = 0), Fintype.card_subtype_eq]
  have heq : (Finset.univ.filter fun τ : F ↦ ∀ q : Fin m, τ ≠ qap.pts q) =
      Finset.univ \ Finset.univ.image qap.pts := by
    ext τ
    simp [eq_comm]
  rw [hne, Fintype.card_subtype, heq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Finset.card_image_of_injective _ qap.pts.injective, Finset.card_fin]
  ring

private lemma exists_not_of_natCard_lt {α : Type*} {V P : α → Prop}
    (hlt : Nat.card {a // V a ∧ P a} < Nat.card {a // V a}) : ∃ a, V a ∧ ¬ P a := by
  by_contra! hall
  exact hlt.ne (Nat.card_congr
    (Equiv.subtypeEquivRight fun a ↦ ⟨And.left, fun h ↦ ⟨h, hall a h⟩⟩))

private lemma sum_C_mul_X_pow_natDegree_le {n : ℕ} (c : Fin n → F) :
    (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.val).natDegree ≤ n - 1 := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun i _ ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)⟩

private lemma poly_of_coeffs_eq_zero_iff {d : ℕ} (c : Fin (d + 1) → F) :
    (∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.X ^ i.val) = 0 ↔ ∀ i, c i = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ by simp [h]⟩
  have hc : (∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.X ^ j.val).coeff i.val = c i := by
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]
  rw [← hc, h, Polynomial.coeff_zero]

private lemma card_roots_le_of_ne_zero [Fintype F] [DecidableEq F] {p : Polynomial F} {d : ℕ}
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ d) :
    (Finset.univ.filter fun x : F ↦ p.eval x = 0).card ≤ d := by
  have hsub : (Finset.univ.filter fun x : F ↦ p.eval x = 0) ⊆ p.roots.toFinset := fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx)
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans hdeg))

private lemma card_filter_sum_pow_eq_zero_le_deg [Fintype F] [DecidableEq F] {d : ℕ}
    (c : Fin (d + 1) → F) {i₀ : Fin (d + 1)} (hc : c i₀ ≠ 0) :
    (Finset.univ.filter fun x : F ↦ (∑ i : Fin (d + 1), c i * x ^ i.val) = 0).card ≤ d := by
  let p : Polynomial F := ∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.X ^ i.val
  have hp : p ≠ 0 := fun h0 ↦ hc ((poly_of_coeffs_eq_zero_iff c).mp h0 i₀)
  have hev : ∀ x : F, p.eval x = ∑ i : Fin (d + 1), c i * x ^ i.val := fun x ↦ by
    simp [p, Polynomial.eval_finsetSum]
  simpa [hev] using card_roots_le_of_ne_zero hp (sum_C_mul_X_pow_natDegree_le c)

private lemma sum_ite_add_le {S : Type*} [Fintype S] (bad : S → Prop) [DecidablePred bad]
    {f : S → ℕ} {M K B : ℕ} (hpt : ∀ s, f s ≤ (if bad s then M else 0) + K)
    (hB : (Finset.univ.filter bad).card ≤ B) : ∑ s, f s ≤ B * M + K * Fintype.card S := by
  calc ∑ s, f s ≤ ∑ s, ((if bad s then M else 0) + K) := Finset.sum_le_sum fun s _ ↦ hpt s
    _ = (Finset.univ.filter bad).card * M + Fintype.card S * K := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ B * M + K * Fintype.card S := by
        rw [mul_comm (Fintype.card S) K]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hB) _

private lemma card_filter_sum_pow_eq_zero_le [Fintype F] [DecidableEq F] {S : Type*} [Fintype S]
    {d : ℕ} (c : S → Fin (d + 1) → F) (i₀ : Fin (d + 1)) {B : ℕ}
    (hB : (Finset.univ.filter fun s : S ↦ c s i₀ = 0).card ≤ B) :
    (Finset.univ.filter fun sx : S × F ↦ (∑ i : Fin (d + 1), c sx.1 i * sx.2 ^ i.val) = 0).card ≤
      B * Fintype.card F + d * Fintype.card S := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine sum_ite_add_le (fun s ↦ c s i₀ = 0) (fun s ↦ ?_) hB
  rw [← Finset.card_filter]
  by_cases hs : c s i₀ = 0
  · simp only [hs, ↓reduceIte]
    exact (Finset.card_filter_le _ _).trans (by simp)
  · simp only [hs, ↓reduceIte, zero_add]
    exact card_filter_sum_pow_eq_zero_le_deg (c s) hs

private structure TauSlice (F : Type u) where
  (uAic vAic wAic uAd vAd wAd a0 b0 c0 uCic vCic wCic : F)
  (aStar bStar cStar aα aβ aδ bβ bγ bδ cα cβ cδ : F)

private def TauSlice.eval (s : TauSlice F) (α β γ δ : F) : F :=
  (γ * δ * (s.aα * α + s.aβ * β + s.aδ * δ + s.a0) + δ * (s.uAic * β + s.vAic * α + s.wAic) +
      γ * (s.uAd * β + s.vAd * α + s.wAd)) * (s.bβ * β + s.bγ * γ + s.bδ * δ + s.b0) -
    (γ * δ * (α * β + (β * s.aStar + α * s.bStar + s.cStar)) +
      γ * δ ^ 2 * (s.cα * α + s.cβ * β + s.cδ * δ + s.c0) +
      δ ^ 2 * (s.uCic * β + s.vCic * α + s.wCic))

private def TauSlice.coeff (s : TauSlice F) : Fin 2 → Fin 3 → Fin 4 → Fin 3 → F :=
  ![![![![0, s.wAd * s.b0, s.wAd * s.bγ],
        ![s.wAic * s.b0, s.a0 * s.b0 + s.wAic * s.bγ + s.wAd * s.bδ - s.cStar, s.a0 * s.bγ],
        ![s.wAic * s.bδ - s.wCic, s.aδ * s.b0 + s.a0 * s.bδ - s.c0, s.aδ * s.bγ],
        ![0, s.aδ * s.bδ - s.cδ, 0]],
      ![![0, s.uAd * s.b0 + s.wAd * s.bβ, s.uAd * s.bγ],
        ![s.uAic * s.b0 + s.wAic * s.bβ,
          s.aβ * s.b0 + s.uAic * s.bγ + s.uAd * s.bδ + s.a0 * s.bβ - s.aStar, s.aβ * s.bγ],
        ![s.uAic * s.bδ - s.uCic, s.aβ * s.bδ + s.aδ * s.bβ - s.cβ, 0], 0],
      ![![0, s.uAd * s.bβ, 0], ![s.uAic * s.bβ, s.aβ * s.bβ, 0], 0, 0]],
    ![![![0, s.vAd * s.b0, s.vAd * s.bγ],
        ![s.vAic * s.b0, s.aα * s.b0 + s.vAic * s.bγ + s.vAd * s.bδ - s.bStar, s.aα * s.bγ],
        ![s.vAic * s.bδ - s.vCic, s.aα * s.bδ - s.cα, 0], 0],
      ![![0, s.vAd * s.bβ, 0], ![s.vAic * s.bβ, s.aα * s.bβ - 1, 0], 0, 0], 0]]

private lemma TauSlice.eval_eq_sum (s : TauSlice F) (α β γ δ : F) :
    s.eval α β γ δ = ∑ i : Fin 2, (∑ j : Fin 3,
      (∑ l : Fin 4, (∑ k : Fin 3, s.coeff i j l k * γ ^ k.val) * δ ^ l.val) * β ^ j.val) * α ^
          i.val := by
  simp [TauSlice.eval, TauSlice.coeff, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

private lemma TauSlice.exists_coeff_ne_zero (s : TauSlice F)
    (hQ : s.aStar * s.bStar - s.cStar ≠ 0) : ∃ i j l k, s.coeff i j l k ≠ 0 := by
  by_contra! hall
  -- Step 1: The `α * β * γ * δ` coefficient gives `aα * bβ = 1`, hence `bβ ≠ 0`.
  have hαβ : s.aα * s.bβ - 1 = 0 := hall 1 1 1 1
  have hbβ : s.bβ ≠ 0 := fun hb ↦
    one_ne_zero (neg_eq_zero.mp (by rw [hb, mul_zero, zero_sub] at hαβ; exact hαβ))
  -- Step 2: Divide out `bβ ≠ 0` to eliminate `1 / γ`, `1 / δ`, and `β` terms in `A₁`.
  have hvAic : s.vAic = 0 := (mul_eq_zero.mp (hall 1 1 1 0)).resolve_right hbβ
  have hvAd : s.vAd = 0 := (mul_eq_zero.mp (hall 1 1 0 1)).resolve_right hbβ
  have huAic : s.uAic = 0 :=
    (by simpa [TauSlice.coeff] using hall 0 2 1 0 : _ ∨ _).resolve_right hbβ
  have huAd : s.uAd = 0 :=
    (by simpa [TauSlice.coeff] using hall 0 2 0 1 : _ ∨ _).resolve_right hbβ
  have haβ : s.aβ = 0 :=
    (by simpa [TauSlice.coeff] using hall 0 2 1 1 : _ ∨ _).resolve_right hbβ
  have hwAic_eq : s.uAic * s.b0 + s.wAic * s.bβ = 0 := hall 0 1 1 0
  have hwAd_eq : s.uAd * s.b0 + s.wAd * s.bβ = 0 := hall 0 1 0 1
  rw [huAic, zero_mul, zero_add] at hwAic_eq
  rw [huAd, zero_mul, zero_add] at hwAd_eq
  have hwAic : s.wAic = 0 := (mul_eq_zero.mp hwAic_eq).resolve_right hbβ
  have hwAd : s.wAd = 0 := (mul_eq_zero.mp hwAd_eq).resolve_right hbβ
  -- Step 3: Combine the `α * γ * δ`, `β * γ * δ`, and `γ * δ` coefficients to force `Q(τ) = 0`.
  have hbStar : s.aα * s.b0 + s.vAic * s.bγ + s.vAd * s.bδ - s.bStar = 0 := hall 1 0 1 1
  have haStar : s.aβ * s.b0 + s.uAic * s.bγ + s.uAd * s.bδ + s.a0 * s.bβ - s.aStar = 0 :=
    hall 0 1 1 1
  have hcStar : s.a0 * s.b0 + s.wAic * s.bγ + s.wAd * s.bδ - s.cStar = 0 := hall 0 0 1 1
  rw [hvAic, hvAd] at hbStar
  rw [haβ, huAic, huAd] at haStar
  rw [hwAic, hwAd] at hcStar
  exact hQ (by linear_combination -s.a0 * s.bβ * hbStar - s.bStar * haStar + hcStar +
    s.a0 * s.b0 * hαβ)

private lemma TauSlice.card_eval_eq_zero_le [Fintype F] [DecidableEq F] (s : TauSlice F)
    (hne : ∃ i j l k, s.coeff i j l k ≠ 0) :
    (Finset.univ.filter fun p : ((F × F) × F) × F ↦
      s.eval p.2 p.1.2 p.1.1.1 p.1.1.2 = 0).card ≤ 8 * Fintype.card F ^ 3 := by
  obtain ⟨i₀, j₀, l₀, k₀, hc⟩ := hne
  have hγ : (Finset.univ.filter fun γ : F ↦
      (∑ k : Fin 3, s.coeff i₀ j₀ l₀ k * γ ^ k.val) = 0).card ≤ 2 :=
    card_filter_sum_pow_eq_zero_le_deg (fun k ↦ s.coeff i₀ j₀ l₀ k) hc
  have hδ := card_filter_sum_pow_eq_zero_le
    (fun (γ : F) (l : Fin 4) ↦ ∑ k : Fin 3, s.coeff i₀ j₀ l k * γ ^ k.val) l₀ hγ
  have hβ := card_filter_sum_pow_eq_zero_le (fun (gd : F × F) (j : Fin 3) ↦
    ∑ l : Fin 4, (∑ k : Fin 3, s.coeff i₀ j l k * gd.1 ^ k.val) * gd.2 ^ l.val) j₀ hδ
  have hα := card_filter_sum_pow_eq_zero_le (fun (gdb : (F × F) × F) (i : Fin 2) ↦
    ∑ j : Fin 3,
      (∑ l : Fin 4, (∑ k : Fin 3, s.coeff i j l k * gdb.1.1 ^ k.val) * gdb.1.2 ^ l.val) *
        gdb.2 ^ j.val) i₀ hβ
  simp only [TauSlice.eval_eq_sum]
  refine hα.trans ?_
  simp only [Fintype.card_prod]
  ring_nf
  rfl

private noncomputable def TauSlice.ofProver (prover : Groth16AlgProver F m nPub nWit)
    (qap : QuadraticArithProgram F m nPub nWit) (x : Fin nPub → F) (τ : F) : TauSlice F :=
  let ic (c : Groth16G1Comb F m nPub nWit) (p : Fin (1 + nPub + nWit) → Polynomial F) :=
    c.cIcConst * (p 0).eval τ + ∑ i, c.cIcPub i * (p (RankOneCS.pubIdx i)).eval τ
  let uv (c : Groth16G1Comb F m nPub nWit) :=
    (∑ k, c.cU k * (qap.uPoly k).eval τ) + ∑ k, c.cV k * (qap.vPoly k).eval τ
  ⟨ic prover.aComb qap.uPoly, ic prover.aComb qap.vPoly, ic prover.aComb qap.wPoly,
    ∑ j, prover.aComb.cWitL j * (qap.uPoly (RankOneCS.witIdx j)).eval τ,
    ∑ j, prover.aComb.cWitL j * (qap.vPoly (RankOneCS.witIdx j)).eval τ,
    (∑ j, prover.aComb.cWitL j * (qap.wPoly (RankOneCS.witIdx j)).eval τ) +
      (∑ i, prover.aComb.cH i * τ ^ i.val) * qap.vanishingPoly.eval τ,
    uv prover.aComb, ∑ k, prover.bComb.bV k * (qap.vPoly k).eval τ, uv prover.cComb,
    ic prover.cComb qap.uPoly, ic prover.cComb qap.vPoly, ic prover.cComb qap.wPoly,
    (qap.aPoly x prover.extractedWitness).eval τ, (qap.bPoly x prover.extractedWitness).eval τ,
    (qap.cPoly x prover.extractedWitness).eval τ + prover.hPoly.eval τ * qap.vanishingPoly.eval τ,
    prover.aComb.cAlpha, prover.aComb.cBeta, prover.aComb.cDelta, prover.bComb.bBeta,
    prover.bComb.bGamma, prover.bComb.bDelta, prover.cComb.cAlpha, prover.cComb.cBeta,
    prover.cComb.cDelta⟩

private lemma sum_wireEval_eq {ι : Type*} [Fintype ι] (qap : QuadraticArithProgram F m nPub nWit)
    (td : Groth16Trapdoor F) (c : ι → F) (idx : ι → Fin (1 + nPub + nWit)) :
    ∑ i, c i * qap.wireEval td (idx i) = (∑ i, c i * (qap.uPoly (idx i)).eval td.τ) * td.β +
      (∑ i, c i * (qap.vPoly (idx i)).eval td.τ) * td.α +
      ∑ i, c i * (qap.wPoly (idx i)).eval td.τ := by
  simp only [qap.wireEval_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma eval_ofProver_eq_zero_of_verify (bp : BilinearPairing F G₁ G₂ Gₜ)
    (prover : Groth16AlgProver F m nPub nWit) (qap : QuadraticArithProgram F m nPub nWit)
    (td : Groth16Trapdoor F) (hγ : td.γ ≠ 0) (hδ : td.δ ≠ 0) (x : Fin nPub → F)
    (hver : groth16Verify bp (groth16Setup bp qap td) x
      (prover.eval (groth16Setup bp qap td))) :
    (TauSlice.ofProver prover qap x td.τ).eval td.α td.β td.γ td.δ = 0 := by
  rw [groth16Verify_iff, Groth16AlgProver.eval_a₁, Groth16AlgProver.eval_b₂,
    Groth16AlgProver.eval_c₁, groth16PubAcc_setup] at hver
  simp only [Groth16G1Comb.eval, Groth16G2Comb.eval, groth16Setup, smul_smul, mul_div_assoc',
    ← Finset.sum_smul, ← Finset.sum_div, ← add_smul, ← mul_assoc, ← Finset.sum_mul,
    bp.pair_smul_gen, bp.smul_pair_gen_inj] at hver
  have hpub := pubEval_add_wit_eq qap td x prover.extractedWitness
  have hh : prover.hPoly.eval td.τ = ∑ i : Fin m, prover.cComb.cH i * td.τ ^ i.val := by
    simp [Groth16AlgProver.hPoly, Polynomial.eval_finsetSum]
  dsimp [Groth16AlgProver.extractedWitness] at hpub
  rw [sum_wireEval_eq qap td prover.aComb.cIcPub RankOneCS.pubIdx,
    sum_wireEval_eq qap td prover.cComb.cIcPub RankOneCS.pubIdx,
    sum_wireEval_eq qap td prover.aComb.cWitL RankOneCS.witIdx, qap.wireEval_apply] at hver
  field_simp [hγ, hδ] at hver
  dsimp only [TauSlice.ofProver, TauSlice.eval, Groth16AlgProver.extractedWitness]
  rw [hh]
  linear_combination hver + td.γ * td.δ * hpub

private lemma exists_ofProver_coeff_ne_zero (prover : Groth16AlgProver F m nPub nWit)
    (qap : QuadraticArithProgram F m nPub nWit) (x : Fin nPub → F) (τ : F)
    (hQ : (qap.targetPoly x prover.extractedWitness -
      prover.hPoly * qap.vanishingPoly).eval τ ≠ 0) :
    ∃ i j l k, (TauSlice.ofProver prover qap x τ).coeff i j l k ≠ 0 := by
  refine (TauSlice.ofProver prover qap x τ).exists_coeff_ne_zero fun h0 ↦ hQ ?_
  rw [Polynomial.eval_sub, qap.eval_targetPoly, Polynomial.eval_mul]
  dsimp only [TauSlice.ofProver] at h0
  linear_combination h0

private lemma targetPoly_sub_hPoly_ne_zero (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (prover : Groth16AlgProver F m nPub nWit) {x : Fin nPub → F}
    (hnot : ¬ cs.Satisfies x prover.extractedWitness) :
    (cs.toQAP pts).targetPoly x prover.extractedWitness -
      prover.hPoly * (cs.toQAP pts).vanishingPoly ≠ 0 :=
  fun h0 ↦ hnot ((cs.satisfies_iff_vanishingPoly_dvd pts x _).mpr
    ⟨prover.hPoly, by linear_combination sub_eq_zero.mp h0⟩)

section MainSoundness

variable (bp : BilinearPairing F G₁ G₂ Gₜ) (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
  (prover : Groth16AlgProver F m nPub nWit)

/-- Quantitative finite-field knowledge soundness: if `prover.extractedWitness` does not satisfy
`cs` on `x`, then `prover` verifies on at most `(2 * m + 7) * |F| ^ 4` valid trapdoors. -/
theorem Groth16AlgProver.natCard_verify_le_of_not_satisfies [Fintype F] (x : Fin nPub → F)
    (hnot : ¬ cs.Satisfies x prover.extractedWitness) :
    Nat.card {td : Groth16Trapdoor F // td.Valid (cs.toQAP pts) ∧
      groth16Verify bp (groth16Setup bp (cs.toQAP pts) td) x
        (prover.eval (groth16Setup bp (cs.toQAP pts) td))} ≤
      (2 * m + 7) * Fintype.card F ^ 4 := by
  classical
  have hm : 0 < m := by
    by_contra hm0
    obtain rfl : m = 0 := by omega
    exact hnot (RankOneCS.satisfies_iff.mpr fun q ↦ q.elim0)
  let qap := cs.toQAP pts
  let Q : Polynomial F :=
    qap.targetPoly x prover.extractedWitness - prover.hPoly * qap.vanishingPoly
  -- Step 1: Bound the roots of the nonzero discrepancy polynomial `Q` by `2 * m - 1`.
  have hQ_deg : Q.natDegree ≤ 2 * m - 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have hlt := cs.degree_toQAP_targetPoly_lt pts hm x prover.extractedWitness
      by_cases ht0 : qap.targetPoly x prover.extractedWitness = 0
      · simp [ht0]
      · rw [Polynomial.degree_eq_natDegree ht0] at hlt
        have hlt' : (qap.targetPoly x prover.extractedWitness).natDegree < 2 * m - 1 := by
          exact_mod_cast hlt
        omega
    · have hhdeg := sum_C_mul_X_pow_natDegree_le prover.cComb.cH
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [qap.natDegree_vanishingPoly]
      change prover.hPoly.natDegree ≤ m - 1 at hhdeg
      omega
  have hQ_roots : (Finset.univ.filter fun τ : F ↦ Q.eval τ = 0).card ≤ 2 * m - 1 :=
    card_roots_le_of_ne_zero (targetPoly_sub_hPoly_ne_zero cs pts prover hnot) hQ_deg
  -- Step 2: Embed accepting valid trapdoors into the zero locus of `TauSlice.ofProver`.
  let f : {td : Groth16Trapdoor F // td.Valid qap ∧
      groth16Verify bp (groth16Setup bp qap td) x (prover.eval (groth16Setup bp qap td))} →
      {p : F × (((F × F) × F) × F) //
        (TauSlice.ofProver prover qap x p.1).eval p.2.2 p.2.1.2 p.2.1.1.1 p.2.1.1.2 = 0} :=
    fun ⟨td, h⟩ ↦ ⟨⟨td.τ, ⟨⟨⟨td.γ, td.δ⟩, td.β⟩, td.α⟩⟩,
      eval_ofProver_eq_zero_of_verify bp prover qap td h.1.1 h.1.2.1 x h.2⟩
  have hf_inj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ hf ↦ by
    simp only [f, Subtype.mk.injEq, Prod.mk.injEq] at hf
    exact Subtype.ext (by ext <;> simp_all)
  -- Step 3: Split over `τ` according to whether `Q(τ) = 0` and apply the 4-variable slice bound.
  refine (Nat.card_le_card_of_injective f hf_inj).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  refine (sum_ite_add_le (M := Fintype.card F ^ 4) (K := 8 * Fintype.card F ^ 3)
    (fun τ ↦ Q.eval τ = 0) (fun τ ↦ ?_) hQ_roots).trans ?_
  · rw [← Finset.card_filter]
    by_cases hτ : Q.eval τ = 0
    · simp only [hτ, ↓reduceIte]
      refine ((Finset.card_filter_le _ _).trans ?_).trans (Nat.le_add_right _ _)
      simp only [Finset.card_univ, Fintype.card_prod]
      ring_nf
      rfl
    · simp only [hτ, ↓reduceIte, zero_add]
      exact (TauSlice.ofProver prover qap x τ).card_eval_eq_zero_le
        (exists_ofProver_coeff_ne_zero prover qap x τ hτ)
  · have h2m : 2 * m - 1 + 8 = 2 * m + 7 := by omega
    calc (2 * m - 1) * Fintype.card F ^ 4 + 8 * Fintype.card F ^ 3 * Fintype.card F
        = (2 * m - 1 + 8) * Fintype.card F ^ 4 := by ring
      _ ≤ (2 * m + 7) * Fintype.card F ^ 4 := by rw [h2m]

/-- Quantitative finite-field language soundness: when `x ∉ cs.language`, no algebraic prover
succeeds on more than `(2 * m + 7) * |F| ^ 4` valid trapdoors. -/
theorem Groth16AlgProver.natCard_verify_le_of_notMem_language [Fintype F]
    {x : Fin nPub → F} (hx : x ∉ cs.language) :
    Nat.card {td : Groth16Trapdoor F // td.Valid (cs.toQAP pts) ∧
      groth16Verify bp (groth16Setup bp (cs.toQAP pts) td) x
        (prover.eval (groth16Setup bp (cs.toQAP pts) td))} ≤ (2 * m + 7) * Fintype.card F ^ 4 :=
  prover.natCard_verify_le_of_not_satisfies bp cs pts x fun hSat ↦
    hx (RankOneCS.mem_language.mpr ⟨prover.extractedWitness, hSat⟩)

/-- Deterministic witness extraction over finite fields exceeding the soundness threshold. -/
theorem Groth16AlgProver.satisfies_extractedWitness_of_forall_valid [Fintype F] (x : Fin nPub → F)
    (hcard : (2 * m + 7) * Fintype.card F ^ 4 <
      Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 2 * (Fintype.card F - m))
    (hall : ∀ td : Groth16Trapdoor F, td.Valid (cs.toQAP pts) →
      groth16Verify bp (groth16Setup bp (cs.toQAP pts) td) x
        (prover.eval (groth16Setup bp (cs.toQAP pts) td))) :
    cs.Satisfies x prover.extractedWitness := by
  by_contra hnot
  obtain ⟨td, htd, hnv⟩ := exists_not_of_natCard_lt
    ((prover.natCard_verify_le_of_not_satisfies bp cs pts x hnot).trans_lt
      (by rw [Groth16Trapdoor.natCard_valid]; exact hcard))
  exact hnv (hall td htd)

end MainSoundness

private lemma exists_sum_pow_ne_zero_of_infinite [Infinite F] {d : ℕ}
    (c : Fin (d + 1) → F) {i₀ : Fin (d + 1)} (hc : c i₀ ≠ 0) (bad : Finset F) :
    ∃ x : F, x ∉ bad ∧ (∑ i : Fin (d + 1), c i * x ^ i.val) ≠ 0 := by
  classical
  let p : Polynomial F := ∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.X ^ i.val
  have hp : p ≠ 0 := fun h0 ↦ hc ((poly_of_coeffs_eq_zero_iff c).mp h0 i₀)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (bad ∪ p.roots.toFinset)
  rw [Finset.mem_union, not_or] at hx
  refine ⟨x, hx.1, fun hev ↦ hx.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr ?_))⟩
  simpa [p, Polynomial.eval_finsetSum] using hev

private lemma TauSlice.exists_eval_ne_zero_of_infinite [Infinite F] (s : TauSlice F)
    (hne : ∃ i j l k, s.coeff i j l k ≠ 0) :
    ∃ α β γ δ : F, γ ≠ 0 ∧ δ ≠ 0 ∧ s.eval α β γ δ ≠ 0 := by
  obtain ⟨i₀, j₀, l₀, k₀, hc⟩ := hne
  obtain ⟨γ, hγ0, hγ⟩ :=
    exists_sum_pow_ne_zero_of_infinite (fun k ↦ s.coeff i₀ j₀ l₀ k) hc {0}
  obtain ⟨δ, hδ0, hδ⟩ := exists_sum_pow_ne_zero_of_infinite
    (fun l ↦ ∑ k : Fin 3, s.coeff i₀ j₀ l k * γ ^ k.val) hγ {0}
  obtain ⟨β, -, hβ⟩ := exists_sum_pow_ne_zero_of_infinite
    (fun j ↦ ∑ l : Fin 4, (∑ k : Fin 3, s.coeff i₀ j l k * γ ^ k.val) * δ ^ l.val) hδ ∅
  obtain ⟨α, -, hα⟩ := exists_sum_pow_ne_zero_of_infinite (fun i ↦ ∑ j : Fin 3,
    (∑ l : Fin 4, (∑ k : Fin 3, s.coeff i j l k * γ ^ k.val) * δ ^ l.val) * β ^ j.val) hβ ∅
  refine ⟨α, β, γ, δ, Finset.notMem_singleton.mp hγ0, Finset.notMem_singleton.mp hδ0, ?_⟩
  rw [TauSlice.eval_eq_sum]
  exact hα

/-- Deterministic algebraic witness extraction over any infinite field `F`. -/
theorem Groth16AlgProver.satisfies_extractedWitness_of_infinite [Infinite F]
    (bp : BilinearPairing F G₁ G₂ Gₜ) (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (prover : Groth16AlgProver F m nPub nWit) (x : Fin nPub → F)
    (hall : ∀ td : Groth16Trapdoor F, td.Valid (cs.toQAP pts) →
      groth16Verify bp (groth16Setup bp (cs.toQAP pts) td) x
        (prover.eval (groth16Setup bp (cs.toQAP pts) td))) :
    cs.Satisfies x prover.extractedWitness := by
  classical
  by_contra hnot
  let qap := cs.toQAP pts
  have hQ_ne := targetPoly_sub_hPoly_ne_zero cs pts prover hnot
  obtain ⟨τ, hτ⟩ := Infinite.exists_notMem_finset (Finset.univ.image qap.pts ∪
    (qap.targetPoly x prover.extractedWitness - prover.hPoly * qap.vanishingPoly).roots.toFinset)
  rw [Finset.mem_union, not_or] at hτ
  have hτ_pts : ∀ q : Fin m, τ ≠ qap.pts q := fun q hq ↦
    hτ.1 (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq.symm⟩)
  have hQτ : (qap.targetPoly x prover.extractedWitness -
      prover.hPoly * qap.vanishingPoly).eval τ ≠ 0 := fun h0 ↦
    hτ.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr h0))
  obtain ⟨α, β, γ, δ, hγ_ne, hδ_ne, hne⟩ :=
    (TauSlice.ofProver prover qap x τ).exists_eval_ne_zero_of_infinite
      (exists_ofProver_coeff_ne_zero prover qap x τ hQτ)
  exact hne (eval_ofProver_eq_zero_of_verify bp prover qap ⟨α, β, γ, δ, τ⟩ hγ_ne hδ_ne x
    (hall ⟨α, β, γ, δ, τ⟩ ⟨hγ_ne, hδ_ne, hτ_pts⟩))

end SoundnessProofs

/-! ### Section 4: Concrete Finite-Field Non-Vacuity Benchmarks -/

scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

scoped instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

open scoped Computability

/-- Distinct evaluation nodes `(0, 1)` in `ZMod 5` for `nonZeroQuadResCS`. -/
def nonZeroQuadResPts5 : Fin 2 ↪ ZMod 5 :=
  ⟨fun q ↦ if q = 0 then 0 else 1, by decide⟩

/-- Over `ZMod 5`, input `x 0 = 4` admits accepting Groth16 proofs for `nonZeroQuadResCS`. -/
theorem nonZeroQuadResCS_exists_groth16Proof (td : Groth16Trapdoor (ZMod 5))
    (htd : td.Valid (nonZeroQuadResCS.toQAP nonZeroQuadResPts5)) :
    ∃ h : Polynomial (ZMod 5), (∀ i ∈ h.support, i < 2) ∧ ∀ r s : ZMod 5,
      groth16Verify (BilinearPairing.self (ZMod 5))
        (groth16Setup (BilinearPairing.self (ZMod 5))
          (nonZeroQuadResCS.toQAP nonZeroQuadResPts5) td) (fun _ ↦ 4)
        (groth16Prove (groth16Setup (BilinearPairing.self (ZMod 5))
          (nonZeroQuadResCS.toQAP nonZeroQuadResPts5) td)
          (fun _ ↦ 4) (fun j ↦ if j = 0 then 2 else 3) h r s) :=
  nonZeroQuadResCS.exists_groth16Proof_of_satisfies nonZeroQuadResPts5
    (BilinearPairing.self (ZMod 5)) td htd nonZeroQuadResCS_satisfies_four

/-- Nonzero quadratic-residue constraint system `w 0 * w 0 = x 0` and `w 0 * w 1 = 1` over
`ZMod 17`. -/
def quadResCS17 : RankOneCS (ZMod 17) 2 1 2 where
  matU := Matrix.of fun _ k ↦ if k = RankOneCS.witIdx 0 then 1 else 0
  matV := Matrix.of fun q k ↦
    if q = 0 then (if k = RankOneCS.witIdx 0 then 1 else 0)
    else (if k = RankOneCS.witIdx 1 then 1 else 0)
  matW := Matrix.of fun q k ↦
    if q = 0 then (if k = RankOneCS.pubIdx 0 then 1 else 0) else (if k = 0 then 1 else 0)

/-- Distinct evaluation nodes `(0, 1)` in `ZMod 17` for `quadResCS17`. -/
def quadResPts17 : Fin 2 ↪ ZMod 17 :=
  ⟨fun q ↦ if q = 0 then 0 else 1, by decide⟩

private lemma quadResCS17_satisfies_iff (x : Fin 1 → ZMod 17) (w : Fin 2 → ZMod 17) :
    quadResCS17.Satisfies x w ↔ w 0 * w 0 = x 0 ∧ w 0 * w 1 = 1 := by
  simp [RankOneCS.satisfies_iff, Fin.forall_fin_two, quadResCS17, Matrix.mulVec, dotProduct]

/-- Over `ZMod 17`, input `x 0 = 4` (witness `(2, 9)`) produces accepting Groth16 proofs. -/
theorem quadResCS17_exists_groth16Proof_four (td : Groth16Trapdoor (ZMod 17))
    (htd : td.Valid (quadResCS17.toQAP quadResPts17)) :
    ∃ h : Polynomial (ZMod 17), (∀ i ∈ h.support, i < 2) ∧ ∀ r s : ZMod 17,
      groth16Verify (BilinearPairing.self (ZMod 17))
        (groth16Setup (BilinearPairing.self (ZMod 17)) (quadResCS17.toQAP quadResPts17) td)
        (fun _ ↦ 4) (groth16Prove (groth16Setup (BilinearPairing.self (ZMod 17))
          (quadResCS17.toQAP quadResPts17) td) (fun _ ↦ 4) (fun j ↦ if j = 0 then 2 else 9)
          h r s) :=
  quadResCS17.exists_groth16Proof_of_satisfies quadResPts17 (BilinearPairing.self (ZMod 17)) td
    htd ((quadResCS17_satisfies_iff _ _).mpr (by decide))

private lemma three_notMem_quadResCS17_language :
    (fun _ ↦ (3 : ZMod 17)) ∉ quadResCS17.language := by
  rw [RankOneCS.mem_language]
  rintro ⟨w, hw⟩
  exact (by decide : ∀ a : ZMod 17, a * a ≠ 3) (w 0) ((quadResCS17_satisfies_iff _ _).mp hw).1

/-- Over `ZMod 17`, the non-residue `x 0 = 3` exhibits a strict Groth16 soundness gap. -/
theorem quadResCS17_soundness_gap_three (prover : Groth16AlgProver (ZMod 17) 2 1 2) :
    Nat.card {td : Groth16Trapdoor (ZMod 17) // td.Valid (quadResCS17.toQAP quadResPts17) ∧
      groth16Verify (BilinearPairing.self (ZMod 17))
        (groth16Setup (BilinearPairing.self (ZMod 17)) (quadResCS17.toQAP quadResPts17) td)
        (fun _ ↦ 3) (prover.eval (groth16Setup (BilinearPairing.self (ZMod 17))
          (quadResCS17.toQAP quadResPts17) td))} <
      Nat.card {td : Groth16Trapdoor (ZMod 17) // td.Valid (quadResCS17.toQAP quadResPts17)} := by
  have hle := prover.natCard_verify_le_of_notMem_language (BilinearPairing.self (ZMod 17))
    quadResCS17 quadResPts17 three_notMem_quadResCS17_language
  rw [ZMod.card 17] at hle
  rw [Groth16Trapdoor.natCard_valid, ZMod.card 17]
  omega

/-- Over `ZMod 17`, every algebraic prover for `x 0 = 3` is rejected by some valid trapdoor. -/
theorem quadResCS17_exists_valid_trapdoor_reject_three
    (prover : Groth16AlgProver (ZMod 17) 2 1 2) :
    ∃ td : Groth16Trapdoor (ZMod 17), td.Valid (quadResCS17.toQAP quadResPts17) ∧
      ¬ groth16Verify (BilinearPairing.self (ZMod 17))
          (groth16Setup (BilinearPairing.self (ZMod 17)) (quadResCS17.toQAP quadResPts17) td)
          (fun _ ↦ 3) (prover.eval (groth16Setup (BilinearPairing.self (ZMod 17))
            (quadResCS17.toQAP quadResPts17) td)) :=
  exists_not_of_natCard_lt (quadResCS17_soundness_gap_three prover)

end Computability

end
