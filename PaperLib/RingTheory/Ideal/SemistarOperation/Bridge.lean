module

public import PaperLib.RingTheory.Ideal.SemistarOperation.Basic
public import PaperLib.RingTheory.Ideal.SemistarOperation.ZeroDivisor

/-!
# Semistar-to-RingStar Embedding and Comparisons

For an integral domain $R$ with fraction field $K$, every domain semistar operation
`s : PaperLib.RingTheory.SemistarOperation R K` embeds into the generalized star-like operations
`PaperLib.RingTheory.RingStarOperation R K` on `Submodule R K`. This module establishes the
canonical order-embedding and compares the domain $v$- and $t$-operations with their zero-divisor
counterparts.

## Main definitions

- `PaperLib.RingTheory.SemistarOperation.toRingStarOperation`: canonical embedding from domain
  semistar operations into `PaperLib.RingTheory.RingStarOperation`.

## Main results

- `PaperLib.RingTheory.SemistarOperation.toRingStarOperation_injective`,
  `PaperLib.RingTheory.SemistarOperation.toRingStarOperation_mono`,
  `PaperLib.RingTheory.SemistarOperation.toRingStarOperation_le_iff`,
  `PaperLib.RingTheory.SemistarOperation.toRingStarOperation_bot`,
  `PaperLib.RingTheory.SemistarOperation.toRingStarOperation_finitary`,
  `PaperLib.RingTheory.SemistarOperation.isFinitary_toRingStarOperation_iff`,
  `PaperLib.RingTheory.SemistarOperation.idealClosure_toRingStarOperation`,
  `PaperLib.RingTheory.SemistarOperation.isQuasiIdeal_toRingStarOperation_iff`,
  `PaperLib.RingTheory.SemistarOperation.isStarFinite_toRingStarOperation_iff`: order and
  structural preservation laws.
- `PaperLib.RingTheory.SemistarOperation.toRingStarOperation_vSemistarOperation_apply_of_ne_bot`,
  `PaperLib.RingTheory.SemistarOperation.toRingStarOperation_vSemistarOperation_le`,
  `PaperLib.RingTheory.SemistarOperation.vRingStarOperation_bot_eq_bot_of_not_isField`,
  `PaperLib.RingTheory.SemistarOperation.toRingStarOperation_vSemistarOperation_of_not_isField`,
  `PaperLib.RingTheory.SemistarOperation.toRingStarOperation_tSemistarOperation_of_not_isField`:
  divisorial and $t$-operation comparisons away from fields.
- `PaperLib.RingTheory.SemistarOperation.toRingStarOperation_vSemistarOperation_int`,
  `PaperLib.RingTheory.SemistarOperation.toRingStarOperation_tSemistarOperation_int`,
  `PaperLib.RingTheory.SemistarOperation.bot_lt_toRingStarOperation_ofSubalgebra_dyadic`,
  `PaperLib.RingTheory.SemistarOperation.not_isFinitary_toRingStarOperation_vSemistarOperation_int`,
  `PaperLib.RingTheory.SemistarOperation.toRingStarOperation_vSemistarOperation_rat_ne`:
  concrete $(\mathbb{Z}, \mathbb{Q})$ and field-boundary $(\mathbb{Q}, \mathbb{Q})$ witnesses.

## References

- A. Okabe and R. Matsuda, *Semistar-operations on integral domains*, Math. J. Toyama Univ.
  **17** (1994), 1–21.
- J. A. Huckaba, *Commutative Rings with Zero Divisors*, Marcel Dekker, 1988.
- R. Gilmer, *Multiplicative Ideal Theory*, Marcel Dekker, 1972.
* Parviz Sahandi, *Minimal Prime Ideals and Semistar Operations*, arXiv:0809.1307 (2008) (source
  licensed under CC-PDDC).
-/

public section

open scoped nonZeroDivisors Pointwise

namespace PaperLib.RingTheory

namespace SemistarOperation

section Bridge

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Embed a domain semistar operation `s : SemistarOperation R K` into `RingStarOperation R K`. -/
@[expose] def toRingStarOperation (s : SemistarOperation R K) : RingStarOperation R K where
  toClosureOperator := s.toClosureOperator
  smul_le' := fun x E ↦ by rw [s.coe_toClosureOperator, s.map_smul]
  map_smul_of_isUnit' := fun u E ↦ s.map_smul (u : K) E

/-- Function-level unfolding of `toRingStarOperation` as the underlying map of `s`. -/
theorem toRingStarOperation_def (s : SemistarOperation R K) :
    (s.toRingStarOperation : Submodule R K → Submodule R K) = s := by rfl

/-- Applying `s.toRingStarOperation` to a submodule `E` yields `s E`. -/
@[simp, grind =] theorem toRingStarOperation_apply (s : SemistarOperation R K)
    (E : Submodule R K) : s.toRingStarOperation E = s E := by rfl

/-- The embedding `toRingStarOperation` is injective. -/
theorem toRingStarOperation_injective :
    Function.Injective (toRingStarOperation (R := R) (K := K)) :=
  fun _ _ h ↦ ext fun E ↦ (toRingStarOperation_apply _ E).symm.trans
    ((DFunLike.congr_fun h E).trans (toRingStarOperation_apply _ E))

/-- The embedding `toRingStarOperation` is monotone. -/
theorem toRingStarOperation_mono : Monotone (toRingStarOperation (R := R) (K := K)) :=
  fun _ _ h ↦ RingStarOperation.le_def.mpr fun E ↦ h E

/-- Order reflection for `toRingStarOperation`: `s₁.toRingStarOperation ≤ s₂.toRingStarOperation`
holds iff `s₁ ≤ s₂`. -/
@[simp, grind =] theorem toRingStarOperation_le_iff {s₁ s₂ : SemistarOperation R K} :
    s₁.toRingStarOperation ≤ s₂.toRingStarOperation ↔ s₁ ≤ s₂ :=
  ⟨fun h E ↦ by simpa using RingStarOperation.le_def.mp h E, fun h ↦ toRingStarOperation_mono h⟩

/-- Embedding the bottom semistar operation `⊥` yields the bottom `RingStarOperation`. -/
@[simp, grind =] theorem toRingStarOperation_bot :
    (⊥ : SemistarOperation R K).toRingStarOperation = ⊥ :=
  RingStarOperation.ext fun E ↦ by simp

/-- Forming the finitary companion commutes with `toRingStarOperation`. -/
@[simp, grind =] theorem toRingStarOperation_finitary (s : SemistarOperation R K) :
    s.toRingStarOperation.finitary = s.finitary.toRingStarOperation :=
  RingStarOperation.ext fun E ↦ Submodule.ext fun x ↦ by
    simp [RingStarOperation.mem_finitary_iff, mem_finitary_iff]

-- Intentionally `@[grind =]` rather than `@[simp]`: `RingStarOperation.isFinitary_iff` and
-- `toRingStarOperation_finitary` already rewrite the LHS (`simpNF`).
/-- A semistar operation is finitary iff its embedded `RingStarOperation` is finitary. -/
@[grind =] theorem isFinitary_toRingStarOperation_iff {s : SemistarOperation R K} :
    s.toRingStarOperation.IsFinitary ↔ s.IsFinitary := by
  rw [RingStarOperation.isFinitary_iff, isFinitary_iff, toRingStarOperation_finitary]
  exact toRingStarOperation_injective.eq_iff

/-- Ideal closure commutes with `toRingStarOperation`. -/
@[simp, grind =] theorem idealClosure_toRingStarOperation (s : SemistarOperation R K)
    (I : Ideal R) : s.toRingStarOperation.idealClosure I = s.idealClosure I := by
  ext r
  rw [RingStarOperation.mem_idealClosure_iff, mem_idealClosure_iff, toRingStarOperation_apply]
  rfl

-- Intentionally `@[grind =]` rather than `@[simp]`: `RingStarOperation.isQuasiIdeal_iff`,
-- `idealClosure_toRingStarOperation`, and `isQuasiIdeal_iff` prove this by `simp` (`simpNF`).
/-- An ideal `I` is a quasi-ideal for `s.toRingStarOperation` iff it is a quasi-ideal for `s`. -/
@[grind =] theorem isQuasiIdeal_toRingStarOperation_iff {s : SemistarOperation R K}
    {I : Ideal R} : s.toRingStarOperation.IsQuasiIdeal I ↔ s.IsQuasiIdeal I := by
  rw [RingStarOperation.isQuasiIdeal_iff, isQuasiIdeal_iff, idealClosure_toRingStarOperation]

/-- A submodule `E` is `s.toRingStarOperation`-finite iff it is `s`-semistar-finite. -/
@[simp, grind =] theorem isStarFinite_toRingStarOperation_iff {s : SemistarOperation R K}
    {E : Submodule R K} : s.toRingStarOperation.IsStarFinite E ↔ s.IsSemistarFinite E := by
  simp only [RingStarOperation.isStarFinite_def, isSemistarFinite_def, toRingStarOperation_apply]

omit [IsDomain R] [IsFractionRing R K] in
private lemma semistarColon_eq_ringColon (E : Submodule R K) : semistarColon E = ringColon E := by
  ext x; rw [mem_semistarColon_iff, mem_ringColon_iff]

/-- On every nonzero submodule `E ≠ ⊥`, `(vSemistarOperation R K).toRingStarOperation` agrees with
`vRingStarOperation R K`. -/
theorem toRingStarOperation_vSemistarOperation_apply_of_ne_bot {E : Submodule R K}
    (hE : E ≠ ⊥) :
    (vSemistarOperation R K).toRingStarOperation E = vRingStarOperation R K E := by
  rw [toRingStarOperation_apply, vSemistarOperation_apply, vSemistarFun_eq_double_colon hE,
    vRingStarOperation_apply, semistarColon_eq_ringColon, semistarColon_eq_ringColon]

/-- The embedded divisorial semistar operation is always bounded above by `vRingStarOperation R K`.
-/
theorem toRingStarOperation_vSemistarOperation_le :
    (vSemistarOperation R K).toRingStarOperation ≤ vRingStarOperation R K := by
  rw [RingStarOperation.le_def]; intro E
  by_cases hE : E = ⊥
  · rw [hE, toRingStarOperation_apply, map_bot]; exact bot_le
  · rw [toRingStarOperation_vSemistarOperation_apply_of_ne_bot hE]

/-- Whenever `R` is not a field, `vRingStarOperation R K` fixes `⊥`. -/
theorem vRingStarOperation_bot_eq_bot_of_not_isField (hR : ¬ IsField R) :
    vRingStarOperation R K ⊥ = ⊥ := by
  have h1 : (1 : Submodule R K) ≠ ⊤ := by
    intro htop
    apply hR
    refine ⟨exists_pair_ne R, mul_comm, fun {a} ha ↦ ?_⟩
    have haK : algebraMap R K a ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ha
    obtain ⟨b, hb⟩ := Submodule.mem_one.mp
      (htop.symm ▸ Submodule.mem_top : (algebraMap R K a)⁻¹ ∈ (1 : Submodule R K))
    exact ⟨b, IsFractionRing.injective R K (by
      rw [_root_.map_mul, hb, mul_inv_cancel₀ haK, _root_.map_one])⟩
  rw [vRingStarOperation_apply]
  have hbot : ringColon (⊥ : Submodule R K) = ⊤ :=
    top_le_iff.mp fun _ _ y hy ↦ by
      rw [(Submodule.mem_bot R).mp hy, mul_zero]; exact Submodule.zero_mem _
  rw [hbot, Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  apply h1
  refine top_le_iff.mp fun z _ ↦ ?_
  simpa only [← mul_assoc, mul_inv_cancel₀ hx0, one_mul] using
    mem_ringColon_iff.mp hx (x⁻¹ * z) Submodule.mem_top

/-- When `R` is not a field, `(vSemistarOperation R K).toRingStarOperation` equals
`vRingStarOperation R K`. -/
theorem toRingStarOperation_vSemistarOperation_of_not_isField (hR : ¬ IsField R) :
    (vSemistarOperation R K).toRingStarOperation = vRingStarOperation R K :=
  RingStarOperation.ext fun E ↦ by
    by_cases hE : E = ⊥
    · rw [hE, toRingStarOperation_apply, map_bot,
        vRingStarOperation_bot_eq_bot_of_not_isField hR]
    · exact toRingStarOperation_vSemistarOperation_apply_of_ne_bot hE

/-- When `R` is not a field, `(tSemistarOperation R K).toRingStarOperation` equals
`tRingStarOperation R K`. -/
theorem toRingStarOperation_tSemistarOperation_of_not_isField (hR : ¬ IsField R) :
    (tSemistarOperation R K).toRingStarOperation = tRingStarOperation R K := by
  rw [tSemistarOperation_def, ← toRingStarOperation_finitary,
    toRingStarOperation_vSemistarOperation_of_not_isField hR, tRingStarOperation_def]

end Bridge

section ConcreteWitnesses

private lemma not_isField_int : ¬ IsField ℤ := fun h ↦ by
  obtain ⟨b, hb⟩ := h.mul_inv_cancel (by decide : (2 : ℤ) ≠ 0)
  omega

/-- Over `(ℤ, ℚ)`, the embedded divisorial semistar operation equals `vRingStarOperation ℤ ℚ`. -/
theorem toRingStarOperation_vSemistarOperation_int :
    (vSemistarOperation ℤ ℚ).toRingStarOperation = vRingStarOperation ℤ ℚ :=
  toRingStarOperation_vSemistarOperation_of_not_isField not_isField_int

/-- Over `(ℤ, ℚ)`, the embedded $t$-semistar operation equals `tRingStarOperation ℤ ℚ`. -/
theorem toRingStarOperation_tSemistarOperation_int :
    (tSemistarOperation ℤ ℚ).toRingStarOperation = tRingStarOperation ℤ ℚ :=
  toRingStarOperation_tSemistarOperation_of_not_isField not_isField_int

/-- Strict lower separation in `RingStarOperation ℤ ℚ` via the embedded dyadic overring
operation. -/
theorem bot_lt_toRingStarOperation_ofSubalgebra_dyadic :
    (⊥ : RingStarOperation ℤ ℚ) < (ofSubalgebra dyadicSubalgebra).toRingStarOperation := by
  rw [← toRingStarOperation_bot]
  exact (toRingStarOperation_le_iff.mpr bot_le).lt_of_ne
    (toRingStarOperation_injective.ne bot_lt_ofSubalgebra_dyadic.ne)

/-- The embedded divisorial operation `(vSemistarOperation ℤ ℚ).toRingStarOperation` is not
finitary. -/
theorem not_isFinitary_toRingStarOperation_vSemistarOperation_int :
    ¬ (vSemistarOperation ℤ ℚ).toRingStarOperation.IsFinitary := by
  rw [isFinitary_toRingStarOperation_iff]
  exact not_isFinitary_vSemistarOperation_int

/-- Field-boundary separation: over `(ℚ, ℚ)`, `(vSemistarOperation ℚ ℚ).toRingStarOperation`
differs from `vRingStarOperation ℚ ℚ` (evaluating at `⊥`). -/
theorem toRingStarOperation_vSemistarOperation_rat_ne :
    (vSemistarOperation ℚ ℚ).toRingStarOperation ≠ vRingStarOperation ℚ ℚ := by
  intro h
  have heq := DFunLike.congr_fun h ⊥
  rw [toRingStarOperation_apply, map_bot, vRingStarOperation_apply] at heq
  have hbot : ringColon (⊥ : Submodule ℚ ℚ) = ⊤ :=
    top_le_iff.mp fun _ _ y hy ↦ by
      rw [(Submodule.mem_bot ℚ).mp hy, mul_zero]; exact Submodule.zero_mem _
  have hone : (1 : Submodule ℚ ℚ) = ⊤ :=
    top_le_iff.mp fun q _ ↦ Submodule.mem_one.mpr ⟨q, rfl⟩
  have htop : ringColon (⊤ : Submodule ℚ ℚ) = ⊤ :=
    top_le_iff.mp fun _ _ _ _ ↦ hone.symm ▸ Submodule.mem_top
  rw [hbot, htop] at heq
  have h1 : (1 : ℚ) ∈ (⊥ : Submodule ℚ ℚ) := heq ▸ Submodule.mem_top
  exact one_ne_zero ((Submodule.mem_bot ℚ).mp h1)

end ConcreteWitnesses

end SemistarOperation

end PaperLib.RingTheory
