module

public import PaperLib.Algebra.MVAlgebra.Completeness
public import PaperLib.Algebra.MVAlgebra.Finite
public import PaperLib.Algebra.MVAlgebra.Hyperarchimedean
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Embeddability Property of MV-Chains

This module proves strong partial MV-embeddability and the Finite Embeddability Property (FEP)
for arbitrary MV-chains into finite Łukasiewicz chains (`MVAlgebra.LukasiewiczChain m`), together
with finite quasi-equational completeness of MV-chains under standard Lean axioms.

## Main declarations

- `MVAlgebra.mvNSMul_succ_self_lukasiewiczChain`, `MVAlgebra.isHyperarchimedean_lukasiewiczChain`,
  `MVAlgebra.LukasiewiczChain.toUnitIntervalHom_def`,
  `MVAlgebra.LukasiewiczChain.toUnitIntervalHom_eq_unitIntervalHom`: `(m + 1) · x = m · x`
  stabilization, hyperarchimedeanity of `LukasiewiczChain m`, and Hölder uniqueness of
  `LukasiewiczChain.toUnitIntervalHom`.
- `MVAlgebra.IsPartialMVEmbedding`: strong partial MV-embeddings on subsets `S : Set A` preserving
  order and all MV-operations whose inputs and output belong to `S`.
- `MVAlgebra.IsMVChain.exists_isPartialMVEmbedding_lukasiewiczChain`,
  `MVAlgebra.IsMVChain.exists_lukasiewiczChain_partial_embedding`,
  `MVAlgebra.IsMVChain.exists_lukasiewiczChain_partial_embedding_fun`,
  `MVAlgebra.IsMVChain.exists_lukasiewiczChain_partial_embedding_finset`: the Finite Embeddability
  Property of arbitrary MV-chains into finite Łukasiewicz chains.
- `MVTerm.eval_eq_of_lukasiewiczChain_quasiIdentity`, `MVTerm.forall_eval_eq_iff_lukasiewiczChain`,
  `MVAlgebra.ChangChain.exists_lukasiewiczChain_partial_embedding_eps`: finite quasi-equational and
  equational completeness of `LukasiewiczChain m` (`1 ≤ m`) and non-vacuity on Chang's
  non-Archimedean MV-chain.

## References

* Diego Castaño, José Patricio Díaz Varela, Gabriel Savoy, *Strong standard completeness
  theorems for S5-modal Lukasiewicz logics*, arXiv:2408.04757 (2024) (source licensed under CC
  BY 4.0).
-/

public section

namespace MVAlgebra

/-! ### Section 1: Finite Łukasiewicz Chains and Real Unit-Interval Embeddings -/

section LukasiewiczChain

open scoped MVAlgebra.LukasiewiczChain

/-- Every element of `LukasiewiczChain m` stabilizes at the `m`-th Łukasiewicz multiple:
`(m + 1) · x = m · x`. -/
theorem mvNSMul_succ_self_lukasiewiczChain (m : ℕ) (x : LukasiewiczChain m) :
    mvNSMul (m + 1) x = mvNSMul m x := by
  ext
  rw [LukasiewiczChain.coe_mvNSMul, LukasiewiczChain.coe_mvNSMul]
  have hx0 : 0 ≤ x.val := x.property.1
  rcases eq_or_lt_of_le hx0 with hx | hx
  · rw [← hx, mul_zero, mul_zero]
  · have hx1 : 1 ≤ x.val := by omega
    have hm1 : (m : ℤ) ≤ (m : ℤ) * x.val := le_mul_of_one_le_right (Int.natCast_nonneg m) hx1
    have hm2 : (m : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * x.val := by
      have hpos : (m : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
      exact le_trans hpos (le_mul_of_one_le_right (by omega) hx1)
    rw [inf_eq_right.mpr hm2, inf_eq_right.mpr hm1]

/-- Every finite Łukasiewicz chain `LukasiewiczChain m` is hyperarchimedean. -/
theorem isHyperarchimedean_lukasiewiczChain (m : ℕ) :
    IsHyperarchimedean (LukasiewiczChain m) :=
  fun x ↦ ⟨m, mvNSMul_succ_self_lukasiewiczChain m x⟩

namespace LukasiewiczChain

/-- Definitional formula for `LukasiewiczChain.toUnitIntervalHom` in `[0, 1]`. -/
theorem toUnitIntervalHom_def {m : ℕ} [NeZero m] (x : LukasiewiczChain m) :
    toUnitIntervalHom m x =
      ⟨(x.val : ℝ) / (m : ℝ), by
        rw [← coe_toUnitIntervalHom_apply m x]; exact (toUnitIntervalHom m x).property⟩ := by
  ext; exact coe_toUnitIntervalHom_apply m x

/-- By Hölder uniqueness, `LukasiewiczChain.toUnitIntervalHom m` agrees with the canonical simple
MV-algebra embedding `(isSimple_lukasiewiczChain m).unitIntervalHom`. -/
theorem toUnitIntervalHom_eq_unitIntervalHom {m : ℕ} [NeZero m] :
    toUnitIntervalHom m = (isSimple_lukasiewiczChain m).unitIntervalHom :=
  (isSimple_lukasiewiczChain m).eq_unitIntervalHom (toUnitIntervalHom m)

end LukasiewiczChain

end LukasiewiczChain

/-! ### Section 2: Strong Partial MV-Embeddings -/

section PartialEmbedding

variable {A B D : Type*} [MVAlgebra A] [MVAlgebra B] [MVAlgebra D]

/-- A map `f : A → B` between MV-algebras is a *strong partial MV-embedding* on `S : Set A` if `f`
is injective on `S`, reflects and preserves `mvLe` on `S`, and preserves `mvZero`, `mvOne`,
`mvNeg`, `mvAdd`, `mvImp`, `mvMul`, `mvSub`, `mvSup`, and `mvInf` whenever the arguments and
resulting value belong to `S`. -/
def IsPartialMVEmbedding (S : Set A) (f : A → B) : Prop :=
  Set.InjOn f S ∧ (∀ a ∈ S, ∀ b ∈ S, mvLe (f a) (f b) ↔ mvLe a b) ∧
  (mvZero ∈ S → f mvZero = mvZero) ∧ (mvOne ∈ S → f mvOne = mvOne) ∧
  (∀ a ∈ S, mvNeg a ∈ S → f (mvNeg a) = mvNeg (f a)) ∧
  (∀ a ∈ S, ∀ b ∈ S, mvAdd a b ∈ S → f (mvAdd a b) = mvAdd (f a) (f b)) ∧
  (∀ a ∈ S, ∀ b ∈ S, mvImp a b ∈ S → f (mvImp a b) = mvImp (f a) (f b)) ∧
  (∀ a ∈ S, ∀ b ∈ S, mvMul a b ∈ S → f (mvMul a b) = mvMul (f a) (f b)) ∧
  (∀ a ∈ S, ∀ b ∈ S, mvSub a b ∈ S → f (mvSub a b) = mvSub (f a) (f b)) ∧
  (∀ a ∈ S, ∀ b ∈ S, mvSup a b ∈ S → f (mvSup a b) = mvSup (f a) (f b)) ∧
  (∀ a ∈ S, ∀ b ∈ S, mvInf a b ∈ S → f (mvInf a b) = mvInf (f a) (f b))

/-- Definitional expansion of `MVAlgebra.IsPartialMVEmbedding`. -/
theorem isPartialMVEmbedding_def (S : Set A) (f : A → B) :
    IsPartialMVEmbedding S f =
      (Set.InjOn f S ∧ (∀ a ∈ S, ∀ b ∈ S, mvLe (f a) (f b) ↔ mvLe a b) ∧
        (mvZero ∈ S → f mvZero = mvZero) ∧ (mvOne ∈ S → f mvOne = mvOne) ∧
        (∀ a ∈ S, mvNeg a ∈ S → f (mvNeg a) = mvNeg (f a)) ∧
        (∀ a ∈ S, ∀ b ∈ S, mvAdd a b ∈ S → f (mvAdd a b) = mvAdd (f a) (f b)) ∧
        (∀ a ∈ S, ∀ b ∈ S, mvImp a b ∈ S → f (mvImp a b) = mvImp (f a) (f b)) ∧
        (∀ a ∈ S, ∀ b ∈ S, mvMul a b ∈ S → f (mvMul a b) = mvMul (f a) (f b)) ∧
        (∀ a ∈ S, ∀ b ∈ S, mvSub a b ∈ S → f (mvSub a b) = mvSub (f a) (f b)) ∧
        (∀ a ∈ S, ∀ b ∈ S, mvSup a b ∈ S → f (mvSup a b) = mvSup (f a) (f b)) ∧
        (∀ a ∈ S, ∀ b ∈ S, mvInf a b ∈ S → f (mvInf a b) = mvInf (f a) (f b))) := by rfl

@[simp, grind =]
theorem isPartialMVEmbedding_iff {S : Set A} {f : A → B} :
    IsPartialMVEmbedding S f ↔
      Set.InjOn f S ∧ (∀ a ∈ S, ∀ b ∈ S, mvLe (f a) (f b) ↔ mvLe a b) ∧
        (mvZero ∈ S → f mvZero = mvZero) ∧ (mvOne ∈ S → f mvOne = mvOne) ∧
        (∀ a ∈ S, mvNeg a ∈ S → f (mvNeg a) = mvNeg (f a)) ∧
        (∀ a ∈ S, ∀ b ∈ S, mvAdd a b ∈ S → f (mvAdd a b) = mvAdd (f a) (f b)) ∧
        (∀ a ∈ S, ∀ b ∈ S, mvImp a b ∈ S → f (mvImp a b) = mvImp (f a) (f b)) ∧
        (∀ a ∈ S, ∀ b ∈ S, mvMul a b ∈ S → f (mvMul a b) = mvMul (f a) (f b)) ∧
        (∀ a ∈ S, ∀ b ∈ S, mvSub a b ∈ S → f (mvSub a b) = mvSub (f a) (f b)) ∧
        (∀ a ∈ S, ∀ b ∈ S, mvSup a b ∈ S → f (mvSup a b) = mvSup (f a) (f b)) ∧
        (∀ a ∈ S, ∀ b ∈ S, mvInf a b ∈ S → f (mvInf a b) = mvInf (f a) (f b)) := by rfl

/-- Underlying injectivity on `S` of a strong partial MV-embedding. -/
theorem IsPartialMVEmbedding.injOn {S : Set A} {f : A → B} (hf : IsPartialMVEmbedding S f) :
    Set.InjOn f S := hf.1

/-- Order reflection and preservation on `S` of a strong partial MV-embedding. -/
theorem IsPartialMVEmbedding.mvLe_iff {S : Set A} {f : A → B} (hf : IsPartialMVEmbedding S f)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S) : mvLe (f a) (f b) ↔ mvLe a b := hf.2.1 a ha b hb

/-- Preservation of `mvZero` when `mvZero ∈ S`. -/
theorem IsPartialMVEmbedding.map_mvZero {S : Set A} {f : A → B} (hf : IsPartialMVEmbedding S f)
    (h0 : mvZero ∈ S) : f mvZero = mvZero := hf.2.2.1 h0

/-- Preservation of `mvOne` when `mvOne ∈ S`. -/
theorem IsPartialMVEmbedding.map_mvOne {S : Set A} {f : A → B} (hf : IsPartialMVEmbedding S f)
    (h1 : mvOne ∈ S) : f mvOne = mvOne := hf.2.2.2.1 h1

/-- Preservation of `mvNeg` when operand and negation belong to `S`. -/
theorem IsPartialMVEmbedding.map_mvNeg {S : Set A} {f : A → B} (hf : IsPartialMVEmbedding S f)
    {a : A} (ha : a ∈ S) (hna : mvNeg a ∈ S) : f (mvNeg a) = mvNeg (f a) := hf.2.2.2.2.1 a ha hna

/-- Preservation of `mvAdd` when operands and Łukasiewicz sum belong to `S`. -/
theorem IsPartialMVEmbedding.map_mvAdd {S : Set A} {f : A → B} (hf : IsPartialMVEmbedding S f)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S) (hab : mvAdd a b ∈ S) :
    f (mvAdd a b) = mvAdd (f a) (f b) := hf.2.2.2.2.2.1 a ha b hb hab

/-- Preservation of `mvImp` when operands and Łukasiewicz implication belong to `S`. -/
theorem IsPartialMVEmbedding.map_mvImp {S : Set A} {f : A → B} (hf : IsPartialMVEmbedding S f)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S) (hab : mvImp a b ∈ S) :
    f (mvImp a b) = mvImp (f a) (f b) := hf.2.2.2.2.2.2.1 a ha b hb hab

/-- Preservation of `mvMul` when operands and Łukasiewicz product belong to `S`. -/
theorem IsPartialMVEmbedding.map_mvMul {S : Set A} {f : A → B} (hf : IsPartialMVEmbedding S f)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S) (hab : mvMul a b ∈ S) :
    f (mvMul a b) = mvMul (f a) (f b) := hf.2.2.2.2.2.2.2.1 a ha b hb hab

/-- Preservation of `mvSub` when operands and truncated difference belong to `S`. -/
theorem IsPartialMVEmbedding.map_mvSub {S : Set A} {f : A → B} (hf : IsPartialMVEmbedding S f)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S) (hab : mvSub a b ∈ S) :
    f (mvSub a b) = mvSub (f a) (f b) := hf.2.2.2.2.2.2.2.2.1 a ha b hb hab

/-- Preservation of `mvSup` when operands and join belong to `S`. -/
theorem IsPartialMVEmbedding.map_mvSup {S : Set A} {f : A → B} (hf : IsPartialMVEmbedding S f)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S) (hab : mvSup a b ∈ S) :
    f (mvSup a b) = mvSup (f a) (f b) := hf.2.2.2.2.2.2.2.2.2.1 a ha b hb hab

/-- Preservation of `mvInf` when operands and meet belong to `S`. -/
theorem IsPartialMVEmbedding.map_mvInf {S : Set A} {f : A → B} (hf : IsPartialMVEmbedding S f)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S) (hab : mvInf a b ∈ S) :
    f (mvInf a b) = mvInf (f a) (f b) := hf.2.2.2.2.2.2.2.2.2.2 a ha b hb hab

/-- Restriction of a strong partial MV-embedding along `T ⊆ S`. -/
theorem IsPartialMVEmbedding.mono {S T : Set A} {f : A → B}
    (hf : IsPartialMVEmbedding S f) (hTS : T ⊆ S) : IsPartialMVEmbedding T f :=
  ⟨hf.injOn.mono hTS, fun _ ha _ hb ↦ hf.mvLe_iff (hTS ha) (hTS hb),
    fun h0 ↦ hf.map_mvZero (hTS h0), fun h1 ↦ hf.map_mvOne (hTS h1),
    fun _ ha hna ↦ hf.map_mvNeg (hTS ha) (hTS hna),
    fun _ ha _ hb hab ↦ hf.map_mvAdd (hTS ha) (hTS hb) (hTS hab),
    fun _ ha _ hb hab ↦ hf.map_mvImp (hTS ha) (hTS hb) (hTS hab),
    fun _ ha _ hb hab ↦ hf.map_mvMul (hTS ha) (hTS hb) (hTS hab),
    fun _ ha _ hb hab ↦ hf.map_mvSub (hTS ha) (hTS hb) (hTS hab),
    fun _ ha _ hb hab ↦ hf.map_mvSup (hTS ha) (hTS hb) (hTS hab),
    fun _ ha _ hb hab ↦ hf.map_mvInf (hTS ha) (hTS hb) (hTS hab)⟩

/-- Composition of strong partial MV-embeddings when `Set.MapsTo f S T`. -/
theorem IsPartialMVEmbedding.comp {S : Set A} {T : Set B} {f : A → B} {g : B → D}
    (hg : IsPartialMVEmbedding T g) (hf : IsPartialMVEmbedding S f) (hST : Set.MapsTo f S T) :
    IsPartialMVEmbedding S (g ∘ f) :=
  ⟨hg.injOn.comp hf.injOn hST,
    fun _ ha _ hb ↦ (hg.mvLe_iff (hST ha) (hST hb)).trans (hf.mvLe_iff ha hb),
    fun h0 ↦ (congrArg g (hf.map_mvZero h0)).trans (hg.map_mvZero (hf.map_mvZero h0 ▸ hST h0)),
    fun h1 ↦ (congrArg g (hf.map_mvOne h1)).trans (hg.map_mvOne (hf.map_mvOne h1 ▸ hST h1)),
    fun _ ha hna ↦ (congrArg g (hf.map_mvNeg ha hna)).trans
      (hg.map_mvNeg (hST ha) (hf.map_mvNeg ha hna ▸ hST hna)),
    fun _ ha _ hb hab ↦ (congrArg g (hf.map_mvAdd ha hb hab)).trans
      (hg.map_mvAdd (hST ha) (hST hb) (hf.map_mvAdd ha hb hab ▸ hST hab)),
    fun _ ha _ hb hab ↦ (congrArg g (hf.map_mvImp ha hb hab)).trans
      (hg.map_mvImp (hST ha) (hST hb) (hf.map_mvImp ha hb hab ▸ hST hab)),
    fun _ ha _ hb hab ↦ (congrArg g (hf.map_mvMul ha hb hab)).trans
      (hg.map_mvMul (hST ha) (hST hb) (hf.map_mvMul ha hb hab ▸ hST hab)),
    fun _ ha _ hb hab ↦ (congrArg g (hf.map_mvSub ha hb hab)).trans
      (hg.map_mvSub (hST ha) (hST hb) (hf.map_mvSub ha hb hab ▸ hST hab)),
    fun _ ha _ hb hab ↦ (congrArg g (hf.map_mvSup ha hb hab)).trans
      (hg.map_mvSup (hST ha) (hST hb) (hf.map_mvSup ha hb hab ▸ hST hab)),
    fun _ ha _ hb hab ↦ (congrArg g (hf.map_mvInf ha hb hab)).trans
      (hg.map_mvInf (hST ha) (hST hb) (hf.map_mvInf ha hb hab ▸ hST hab))⟩

end PartialEmbedding

end MVAlgebra

/-- Every injective MV-homomorphism `φ : MVHom A B` induces a strong partial MV-embedding on any
subset `S : Set A`. -/
theorem MVHom.isPartialMVEmbedding {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (φ : MVHom A B) (hφ : Function.Injective φ) (S : Set A) :
    MVAlgebra.IsPartialMVEmbedding S φ := by
  refine (MVAlgebra.isPartialMVEmbedding_iff).mpr ⟨hφ.injOn, ?_, fun _ ↦ φ.map_mvZero,
    fun _ ↦ φ.map_mvOne, fun a _ _ ↦ φ.map_mvNeg a, fun a _ b _ _ ↦ φ.map_mvAdd a b,
    fun a _ b _ _ ↦ φ.map_mvImp a b, fun a _ b _ _ ↦ φ.map_mvMul a b,
    fun a _ b _ _ ↦ φ.map_mvSub a b, fun a _ b _ _ ↦ φ.map_mvSup a b,
    fun a _ b _ _ ↦ φ.map_mvInf a b⟩
  intro a _ b _
  rw [MVAlgebra.mvLe_iff_mvImp_eq_one, MVAlgebra.mvLe_iff_mvImp_eq_one, ← φ.map_mvImp,
    ← φ.map_mvOne, hφ.eq_iff]

namespace MVAlgebra

/-! ### Section 3: The Finite Embeddability Property of MV-Chains -/

section FiniteEmbeddability

open scoped MVAlgebra.LukasiewiczChain

private def stdBasisInt {N : ℕ} (j : Fin N) : Fin N → ℤ := fun k ↦ if k = j then 1 else 0

private lemma sum_stdBasisInt_zsmul {G : Type*} [AddCommGroup G] {N : ℕ}
    (x : Fin N → G) (j : Fin N) : ∑ k, stdBasisInt j k • x k = x j := by simp [stdBasisInt]

private lemma sum_add_zsmul {G : Type*} [AddCommGroup G] {N : ℕ}
    (x : Fin N → G) (c₁ c₂ : Fin N → ℤ) :
    ∑ k, (c₁ + c₂) k • x k = (∑ k, c₁ k • x k) + (∑ k, c₂ k • x k) := by
  simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma sum_sub_zsmul {G : Type*} [AddCommGroup G] {N : ℕ}
    (x : Fin N → G) (c₁ c₂ : Fin N → ℤ) :
    ∑ k, (c₁ - c₂) k • x k = (∑ k, c₁ k • x k) - (∑ k, c₂ k • x k) := by
  simp [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private lemma sum_stdBasisInt_rat {N : ℕ} (q : Fin N → ℚ) (j : Fin N) :
    ∑ k, (stdBasisInt j k : ℚ) * q k = q j := by simp [stdBasisInt]

private lemma sum_add_rat {N : ℕ} (q : Fin N → ℚ) (c₁ c₂ : Fin N → ℤ) :
    ∑ k, ((c₁ + c₂) k : ℚ) * q k = (∑ k, (c₁ k : ℚ) * q k) + (∑ k, (c₂ k : ℚ) * q k) := by
  simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma sum_sub_rat {N : ℕ} (q : Fin N → ℚ) (c₁ c₂ : Fin N → ℤ) :
    ∑ k, ((c₁ - c₂) k : ℚ) * q k = (∑ k, (c₁ k : ℚ) * q k) - (∑ k, (c₂ k : ℚ) * q k) := by
  simp [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma exists_common_den_int_scale {N : ℕ} (q : Fin N → ℚ) :
    ∃ (M : ℕ) (_ : 1 ≤ M) (z : Fin N → ℤ), ∀ i : Fin N, (z i : ℚ) = q i * (M : ℚ) := by
  let M : ℕ := ∏ i : Fin N, (q i).den
  have hM_pos : 0 < M :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (q i).den_pos.ne')
  let z : Fin N → ℤ := fun i ↦ (q i).num * ((M / (q i).den : ℕ) : ℤ)
  refine ⟨M, hM_pos, z, fun i ↦ ?_⟩
  have hdvd : (q i).den ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hM_eq : (q i).den * (M / (q i).den) = M := Nat.mul_div_cancel' hdvd
  have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_pos.ne'
  have hM_rat : ((q i).den : ℚ) * ((M / (q i).den : ℕ) : ℚ) = (M : ℚ) := by exact_mod_cast hM_eq
  calc
    (z i : ℚ) = ((q i).num : ℚ) * ((M / (q i).den : ℕ) : ℚ) := by
      dsimp only [z]; rw [Int.cast_mul, Int.cast_natCast]
    _ = (((q i).num : ℚ) / ((q i).den : ℚ)) * (((q i).den : ℚ) * ((M / (q i).den : ℕ) : ℚ)) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hden_ne]
    _ = q i * (M : ℚ) := by rw [Rat.num_div_den, hM_rat]

private lemma exists_icc_finset_rat_unit {G : Type*}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)]
    (hu : 0 < u) (K : Finset (Set.Icc (0 : G) u)) :
    ∃ ρ : K → ℚ,
      (∀ x : K, 0 ≤ ρ x ∧ ρ x ≤ 1) ∧
      (∀ x y : K, (x.val : G) < (y.val : G) → ρ x < ρ y) ∧
      (∀ x : K, x.val = mvZero → ρ x = 0) ∧
      (∀ x : K, x.val = mvOne → ρ x = 1) ∧
      (∀ x y : K, y.val = mvNeg x.val → ρ y = 1 - ρ x) ∧
      (∀ x y w : K, w.val = mvAdd x.val y.val → ρ w = (ρ x + ρ y) ⊓ 1) := by
  classical
  let n : ℕ := K.card
  let eK : Fin n ≃ K := K.equivFin.symm
  let v : Fin n → G := fun i ↦ ((eK i).val : G)
  let xG : Fin (n + 1) → G := Fin.cases u v
  let idxs : List (Fin n) := List.finRange n
  let pairs : List (Fin n × Fin n) := idxs.flatMap fun i ↦ idxs.map fun j ↦ (i, j)
  let triples : List (Fin n × Fin n × Fin n) :=
    pairs.flatMap fun p ↦ idxs.map fun k ↦ (p.1, p.2, k)
  have hmem_idxs (i : Fin n) : i ∈ idxs := List.mem_finRange i
  have hmem_pairs (p : Fin n × Fin n) : p ∈ pairs :=
    List.mem_flatMap.mpr ⟨p.1, hmem_idxs p.1, List.mem_map.mpr ⟨p.2, hmem_idxs p.2, rfl⟩⟩
  have hmem_triples (t : Fin n × Fin n × Fin n) : t ∈ triples :=
    List.mem_flatMap.mpr ⟨(t.1, t.2.1), hmem_pairs _,
      List.mem_map.mpr ⟨t.2.2, hmem_idxs t.2.2, rfl⟩⟩
  let eqs0 := (idxs.filter fun i ↦ decide (v i = 0)).map fun i ↦ stdBasisInt i.succ
  let eqs1 := (idxs.filter fun i ↦ decide (v i = u)).map fun i ↦
    stdBasisInt i.succ - stdBasisInt (0 : Fin (n + 1))
  let eqsNeg := (pairs.filter fun p ↦ decide (v p.2 = u - v p.1)).map fun p ↦
    stdBasisInt p.2.succ + stdBasisInt p.1.succ - stdBasisInt (0 : Fin (n + 1))
  let eqsAdd := (triples.filter fun t ↦ decide (v t.2.2 = v t.1 + v t.2.1)).map fun t ↦
    stdBasisInt t.2.2.succ - stdBasisInt t.1.succ - stdBasisInt t.2.1.succ
  let gesLo := idxs.map fun i ↦ stdBasisInt i.succ
  let gesHi := idxs.map fun i ↦ stdBasisInt (0 : Fin (n + 1)) - stdBasisInt i.succ
  let gesAddLe := (pairs.filter fun p ↦ decide (v p.1 + v p.2 ≤ u)).map fun p ↦
    stdBasisInt (0 : Fin (n + 1)) - stdBasisInt p.1.succ - stdBasisInt p.2.succ
  let gesAddGe := (pairs.filter fun p ↦ decide (u ≤ v p.1 + v p.2)).map fun p ↦
    stdBasisInt p.1.succ + stdBasisInt p.2.succ - stdBasisInt (0 : Fin (n + 1))
  let gts := (pairs.filter fun p ↦ decide (v p.1 < v p.2)).map fun p ↦
    stdBasisInt p.2.succ - stdBasisInt p.1.succ
  have heqs : ∀ c ∈ eqs0 ++ (eqs1 ++ (eqsNeg ++ eqsAdd)), ∑ r, c r • xG r = 0 := by
    intro c hc; rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      rw [sum_stdBasisInt_zsmul]; exact of_decide_eq_true (List.mem_filter.mp hi).2
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      rw [sum_sub_zsmul, sum_stdBasisInt_zsmul, sum_stdBasisInt_zsmul]
      exact sub_eq_zero.mpr (of_decide_eq_true (List.mem_filter.mp hi).2)
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      rw [sum_sub_zsmul, sum_add_zsmul, sum_stdBasisInt_zsmul, sum_stdBasisInt_zsmul,
        sum_stdBasisInt_zsmul]
      change v p.2 + v p.1 - u = 0
      rw [of_decide_eq_true (List.mem_filter.mp hp).2, sub_add_cancel, sub_self]
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      rw [sum_sub_zsmul, sum_sub_zsmul, sum_stdBasisInt_zsmul, sum_stdBasisInt_zsmul,
        sum_stdBasisInt_zsmul]
      change v t.2.2 - v t.1 - v t.2.1 = 0
      rw [of_decide_eq_true (List.mem_filter.mp ht).2]; abel
  have hges : ∀ b ∈ gesLo ++ (gesHi ++ (gesAddLe ++ gesAddGe)), 0 ≤ ∑ r, b r • xG r := by
    intro b hb; rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      rw [sum_stdBasisInt_zsmul]; exact (eK i).val.property.1
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      rw [sum_sub_zsmul, sum_stdBasisInt_zsmul, sum_stdBasisInt_zsmul]
      exact sub_nonneg.mpr (eK i).val.property.2
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      rw [sum_sub_zsmul, sum_sub_zsmul, sum_stdBasisInt_zsmul, sum_stdBasisInt_zsmul,
        sum_stdBasisInt_zsmul]
      change 0 ≤ u - v p.1 - v p.2; rw [sub_sub]
      exact sub_nonneg.mpr (of_decide_eq_true (List.mem_filter.mp hp).2)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      rw [sum_sub_zsmul, sum_add_zsmul, sum_stdBasisInt_zsmul, sum_stdBasisInt_zsmul,
        sum_stdBasisInt_zsmul]
      exact sub_nonneg.mpr (of_decide_eq_true (List.mem_filter.mp hp).2)
  have hgts : ∀ d ∈ gts, 0 < ∑ r, d r • xG r := by
    intro d hd; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    rw [sum_sub_zsmul, sum_stdBasisInt_zsmul, sum_stdBasisInt_zsmul]
    exact sub_pos.mpr (of_decide_eq_true (List.mem_filter.mp hp).2)
  obtain ⟨q, hq0, hq_eq, hq_ge, hq_gt⟩ :=
    Order.exists_rat_unit_solution_le_of_linearOrderedAddCommGroup
      (eqs0 ++ (eqs1 ++ (eqsNeg ++ eqsAdd)))
      (gesLo ++ (gesHi ++ (gesAddLe ++ gesAddGe))) gts ⟨xG, hu, heqs, hges, hgts⟩
  have hv_symm (x : K) : v (eK.symm x) = (x.val : G) := by simp [v]
  refine ⟨fun x ↦ q (eK.symm x).succ, fun x ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hq_ge _ (List.mem_append_left _
      (List.mem_map.mpr ⟨eK.symm x, hmem_idxs _, rfl⟩))
    rwa [sum_stdBasisInt_rat] at h
  · have h := hq_ge _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨eK.symm x, hmem_idxs _, rfl⟩)))
    rw [sum_sub_rat, sum_stdBasisInt_rat, sum_stdBasisInt_rat, hq0] at h; linarith
  · intro x y hlt
    have h := hq_gt _ (List.mem_map.mpr ⟨(eK.symm x, eK.symm y),
      List.mem_filter.mpr ⟨hmem_pairs _, decide_eq_true (by simpa [hv_symm] using hlt)⟩, rfl⟩)
    rw [sum_sub_rat, sum_stdBasisInt_rat, sum_stdBasisInt_rat] at h; linarith
  · intro x hx
    have h := hq_eq _ (List.mem_append_left _ (List.mem_map.mpr ⟨eK.symm x,
      List.mem_filter.mpr ⟨hmem_idxs _, decide_eq_true (by rw [hv_symm, hx, coe_mvZero_icc])⟩,
      rfl⟩))
    rwa [sum_stdBasisInt_rat] at h
  · intro x hx
    have h := hq_eq _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨eK.symm x, List.mem_filter.mpr ⟨hmem_idxs _,
        decide_eq_true (by rw [hv_symm, hx, coe_mvOne_icc])⟩, rfl⟩)))
    rw [sum_sub_rat, sum_stdBasisInt_rat, sum_stdBasisInt_rat, hq0] at h; linarith
  · intro x y hxy
    have h := hq_eq _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨(eK.symm x, eK.symm y), List.mem_filter.mpr ⟨hmem_pairs _,
        decide_eq_true (by rw [hv_symm, hv_symm, hxy, coe_mvNeg_icc])⟩, rfl⟩))))
    rw [sum_sub_rat, sum_add_rat, sum_stdBasisInt_rat, sum_stdBasisInt_rat, sum_stdBasisInt_rat,
      hq0] at h
    linarith
  · intro x y w hxyw
    have hw_val : (w.val : G) = ((x.val : G) + (y.val : G)) ⊓ u := by rw [hxyw, coe_mvAdd_icc]
    rcases le_total ((x.val : G) + (y.val : G)) u with hle | hge
    · have hw_add : (w.val : G) = (x.val : G) + (y.val : G) := hw_val.trans (inf_eq_left.mpr hle)
      have h1 := hq_eq _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_map.mpr ⟨(eK.symm x, eK.symm y, eK.symm w),
          List.mem_filter.mpr ⟨hmem_triples _,
            decide_eq_true (by rw [hv_symm, hv_symm, hv_symm, hw_add])⟩, rfl⟩))))
      have h2 := hq_ge _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map.mpr ⟨(eK.symm x, eK.symm y),
          List.mem_filter.mpr ⟨hmem_pairs _, decide_eq_true (by rwa [hv_symm, hv_symm])⟩, rfl⟩))))
      rw [sum_sub_rat, sum_sub_rat, sum_stdBasisInt_rat, sum_stdBasisInt_rat,
        sum_stdBasisInt_rat] at h1 h2
      rw [hq0] at h2
      rw [inf_eq_left.mpr (by linarith)]; linarith
    · have hw_u : (w.val : G) = u := hw_val.trans (inf_eq_right.mpr hge)
      have h1 := hq_eq _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨eK.symm w, List.mem_filter.mpr ⟨hmem_idxs _,
          decide_eq_true (by rw [hv_symm, hw_u])⟩, rfl⟩)))
      have h2 := hq_ge _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_map.mpr ⟨(eK.symm x, eK.symm y),
          List.mem_filter.mpr ⟨hmem_pairs _, decide_eq_true (by rwa [hv_symm, hv_symm])⟩, rfl⟩))))
      rw [sum_sub_rat, sum_stdBasisInt_rat, sum_stdBasisInt_rat, hq0] at h1
      rw [sum_sub_rat, sum_add_rat, sum_stdBasisInt_rat, sum_stdBasisInt_rat,
        sum_stdBasisInt_rat, hq0] at h2
      rw [inf_eq_right.mpr (by linarith)]; linarith

private lemma exists_icc_finset_lukasiewiczChain {G : Type*}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)]
    (hu : 0 < u) (K : Finset (Set.Icc (0 : G) u)) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (φ : K → LukasiewiczChain m),
      (∀ x y : K, (x.val : G) < (y.val : G) → (φ x : ℤ) < (φ y : ℤ)) ∧
      (∀ x : K, x.val = mvZero → φ x = mvZero) ∧
      (∀ x : K, x.val = mvOne → φ x = mvOne) ∧
      (∀ x y : K, y.val = mvNeg x.val → φ y = mvNeg (φ x)) ∧
      (∀ x y z : K, z.val = mvAdd x.val y.val → φ z = mvAdd (φ x) (φ y)) := by
  classical
  obtain ⟨ρ, hρ_bnd, hρ_lt, hρ0, hρ1, hρNeg, hρAdd⟩ := exists_icc_finset_rat_unit hu K
  let eK : Fin K.card ≃ K := K.equivFin.symm
  obtain ⟨m, hm, z, hz⟩ := exists_common_den_int_scale (fun i ↦ ρ (eK i))
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hz_eq (x : K) : (z (eK.symm x) : ℚ) = ρ x * (m : ℚ) := by simpa using hz (eK.symm x)
  let φ : K → LukasiewiczChain m := fun x ↦
    ⟨z (eK.symm x), by
      have h1 : (0 : ℚ) ≤ (z (eK.symm x) : ℚ) := by
        rw [hz_eq]; exact mul_nonneg (hρ_bnd x).1 hm_pos.le
      exact_mod_cast h1, by
      have h2 : (z (eK.symm x) : ℚ) ≤ ((m : ℤ) : ℚ) := by
        rw [hz_eq, Int.cast_natCast]; nlinarith [(hρ_bnd x).2]
      exact_mod_cast h2⟩
  refine ⟨m, hm, φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hlt
    have hz_lt : (z (eK.symm x) : ℚ) < (z (eK.symm y) : ℚ) := by
      rw [hz_eq, hz_eq]; exact mul_lt_mul_of_pos_right (hρ_lt x y hlt) hm_pos
    exact_mod_cast hz_lt
  · intro x hx; ext; change z (eK.symm x) = 0
    exact Int.cast_injective (α := ℚ) (by rw [hz_eq, hρ0 x hx, zero_mul, Int.cast_zero])
  · intro x hx; ext; change z (eK.symm x) = (m : ℤ)
    exact Int.cast_injective (α := ℚ) (by rw [hz_eq, hρ1 x hx, one_mul, Int.cast_natCast])
  · intro x y hxy; ext; change z (eK.symm y) = (m : ℤ) - z (eK.symm x)
    exact Int.cast_injective (α := ℚ)
      (by rw [hz_eq, hρNeg x y hxy, sub_mul, one_mul, ← hz_eq, Int.cast_sub, Int.cast_natCast])
  · intro x y w hxyw; ext
    change z (eK.symm w) = (z (eK.symm x) + z (eK.symm y)) ⊓ (m : ℤ)
    apply Int.cast_injective (α := ℚ)
    rw [hz_eq, hρAdd x y w hxyw, min_mul_of_nonneg _ _ hm_pos.le, add_mul, one_mul,
      ← hz_eq, ← hz_eq, Int.cast_min, Int.cast_add, Int.cast_natCast]

private lemma mvInf_eq_left_of_mvLe {A : Type*} [MVAlgebra A] {x y : A} (h : mvLe x y) :
    mvInf x y = x := by
  rw [mvInf_def, mvSup_comm, mvSup_eq_right_of_mvLe (mvNeg_mvLe_mvNeg_iff.mpr h), mvNeg_neg]

private noncomputable def finsetStep {C : Type*} [MVAlgebra C] [DecidableEq C]
    (U : Finset C) : Finset C :=
  U ∪ {mvZero, mvOne} ∪ U.image mvNeg ∪ (U ×ˢ U).image fun p ↦ mvAdd p.1 p.2

private lemma subset_finsetStep {C : Type*} [MVAlgebra C] [DecidableEq C] (U : Finset C) :
    U ⊆ finsetStep U :=
  fun _ hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))

private lemma mvZero_mem_finsetStep {C : Type*} [MVAlgebra C] [DecidableEq C] (U : Finset C) :
    mvZero ∈ finsetStep U :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)))

private lemma mvOne_mem_finsetStep {C : Type*} [MVAlgebra C] [DecidableEq C] (U : Finset C) :
    mvOne ∈ finsetStep U :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)))

private lemma mvNeg_mem_finsetStep {C : Type*} [MVAlgebra C] [DecidableEq C] {U : Finset C}
    {a : C} (ha : a ∈ U) : mvNeg a ∈ finsetStep U :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))

private lemma mvAdd_mem_finsetStep {C : Type*} [MVAlgebra C] [DecidableEq C] {U : Finset C}
    {a b : C} (ha : a ∈ U) (hb : b ∈ U) : mvAdd a b ∈ finsetStep U :=
  Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)

/-- **Strong Finite Embeddability Property of MV-Chains**: for every MV-chain `C` and every finite
subset `S : Set C`, there exist `m ≥ 1` and a function `f : C → LukasiewiczChain m` supported on
`S` (`∀ x ∉ S, f x = mvZero`) that is a strong partial MV-embedding on `S`. -/
theorem IsMVChain.exists_isPartialMVEmbedding_lukasiewiczChain {C : Type*} [MVAlgebra C]
    (hC : IsMVChain C) {S : Set C} (hS : S.Finite) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (f : C → LukasiewiczChain m),
      IsPartialMVEmbedding S f ∧ ∀ x ∉ S, f x = mvZero := by
  classical
  obtain ⟨G, iA, iL, iO, u, hf, hu, e, he0, heNeg, heAdd⟩ := exists_totalAddCommGroup_iccEquiv hC
  let _ : AddCommGroup G := iA
  let _ : LinearOrder G := iL
  let _ : IsOrderedAddMonoid G := iO
  let _ : Fact (0 ≤ u) := hf
  let eHom : MVHom C (Set.Icc (0 : G) u) := ⟨e, he0, heNeg, heAdd⟩
  have he_le (a b : C) : mvLe a b ↔ (e a : G) ≤ (e b : G) := by
    have hhom := (eHom.isPartialMVEmbedding e.injective Set.univ).mvLe_iff
      (Set.mem_univ a) (Set.mem_univ b)
    exact hhom.symm.trans (mvLe_icc_iff.trans Subtype.mk_le_mk)
  let S₀ : Finset C := hS.toFinset
  let U₁ : Finset C := finsetStep S₀
  let U₂ : Finset C := finsetStep U₁
  have hS_U₁ {x : C} (hx : x ∈ S) : x ∈ U₁ := subset_finsetStep S₀ (hS.mem_toFinset.mpr hx)
  have hU₁_U₂ {x : C} (hx : x ∈ U₁) : x ∈ U₂ := subset_finsetStep U₁ hx
  have hS_U₂ {x : C} (hx : x ∈ S) : x ∈ U₂ := hU₁_U₂ (hS_U₁ hx)
  let K : Finset (Set.Icc (0 : G) u) := U₂.map e.toEmbedding
  obtain ⟨m, hm, φ, hmono, hφ0, hφ1, hφNeg, hφAdd⟩ := exists_icc_finset_lukasiewiczChain hu K
  let F : U₂ → LukasiewiczChain m := fun x ↦
    φ ⟨e x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
  have hF_lt {x y : U₂} (hlt : (e x.val : G) < (e y.val : G)) : (F x : ℤ) < (F y : ℤ) :=
    hmono _ _ hlt
  have hF_le_iff (x y : U₂) : mvLe (F x) (F y) ↔ mvLe x.val y.val := by
    rw [mvLe_icc_iff, Subtype.mk_le_mk, he_le]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra hnot
      exact (lt_of_not_ge hnot |> hF_lt).not_ge h
    · rcases eq_or_lt_of_le h with heq | hlt
      · have hx_eq : x = y := Subtype.ext (e.injective (Subtype.ext heq))
        rw [hx_eq]
      · exact (hF_lt hlt).le
  have hF_inj : Function.Injective F := fun x y hxy ↦ by
    have hle1 : mvLe x.val y.val := (hF_le_iff x y).mp (hxy ▸ mvLe_refl _)
    have hle2 : mvLe y.val x.val := (hF_le_iff y x).mp (hxy ▸ mvLe_refl _)
    exact Subtype.ext (mvLe_antisymm hle1 hle2)
  have hF_neg {x y : U₂} (h : y.val = mvNeg x.val) : F y = mvNeg (F x) :=
    hφNeg _ _ (by dsimp only; rw [h]; exact heNeg x.val)
  have hF_add {x y w : U₂} (h : w.val = mvAdd x.val y.val) : F w = mvAdd (F x) (F y) :=
    hφAdd _ _ _ (by dsimp only; rw [h]; exact heAdd x.val y.val)
  let f : C → LukasiewiczChain m := fun x ↦ if hx : x ∈ S then F ⟨x, hS_U₂ hx⟩ else mvZero
  have hf_on {x : C} (hx : x ∈ S) : f x = F ⟨x, hS_U₂ hx⟩ := by simp [f, hx]
  refine ⟨m, hm, f, (isPartialMVEmbedding_iff).mpr ?_, fun x hx ↦ by simp [f, hx]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rw [hf_on ha, hf_on hb] at hab
    exact congrArg Subtype.val (hF_inj hab)
  · intro a ha b hb
    rw [hf_on ha, hf_on hb]
    exact hF_le_iff ⟨a, hS_U₂ ha⟩ ⟨b, hS_U₂ hb⟩
  · intro h0
    rw [hf_on h0]
    exact hφ0 _ he0
  · intro h1
    rw [hf_on h1]
    exact hφ1 _ eHom.map_mvOne
  · intro a ha hna
    rw [hf_on hna, hf_on ha]
    exact hF_neg rfl
  · intro a ha b hb hab
    rw [hf_on hab, hf_on ha, hf_on hb]
    exact hF_add rfl
  · intro a ha b hb hab
    have hna : mvNeg a ∈ U₂ := hU₁_U₂ (mvNeg_mem_finsetStep (hS.mem_toFinset.mpr ha))
    rw [hf_on hab, hf_on ha, hf_on hb]
    calc
      F ⟨mvImp a b, hS_U₂ hab⟩ = mvAdd (F ⟨mvNeg a, hna⟩) (F ⟨b, hS_U₂ hb⟩) :=
        hF_add (mvImp_def a b)
      _ = mvAdd (mvNeg (F ⟨a, hS_U₂ ha⟩)) (F ⟨b, hS_U₂ hb⟩) := by
        rw [hF_neg (x := ⟨a, hS_U₂ ha⟩) (y := ⟨mvNeg a, hna⟩) rfl]
      _ = mvImp (F ⟨a, hS_U₂ ha⟩) (F ⟨b, hS_U₂ hb⟩) := (mvImp_def _ _).symm
  · intro a ha b hb hab
    have hna₁ : mvNeg a ∈ U₁ := mvNeg_mem_finsetStep (hS.mem_toFinset.mpr ha)
    have hnb₁ : mvNeg b ∈ U₁ := mvNeg_mem_finsetStep (hS.mem_toFinset.mpr hb)
    have hsum : mvAdd (mvNeg a) (mvNeg b) ∈ U₂ := mvAdd_mem_finsetStep hna₁ hnb₁
    rw [hf_on hab, hf_on ha, hf_on hb]
    calc
      F ⟨mvMul a b, hS_U₂ hab⟩ = mvNeg (F ⟨mvAdd (mvNeg a) (mvNeg b), hsum⟩) :=
        hF_neg (mvMul_def a b)
      _ = mvNeg (mvAdd (F ⟨mvNeg a, hU₁_U₂ hna₁⟩) (F ⟨mvNeg b, hU₁_U₂ hnb₁⟩)) := by
        rw [hF_add (x := ⟨mvNeg a, hU₁_U₂ hna₁⟩) (y := ⟨mvNeg b, hU₁_U₂ hnb₁⟩)
          (w := ⟨mvAdd (mvNeg a) (mvNeg b), hsum⟩) rfl]
      _ = mvNeg (mvAdd (mvNeg (F ⟨a, hS_U₂ ha⟩)) (mvNeg (F ⟨b, hS_U₂ hb⟩))) := by
        rw [hF_neg (x := ⟨a, hS_U₂ ha⟩) (y := ⟨mvNeg a, hU₁_U₂ hna₁⟩) rfl,
          hF_neg (x := ⟨b, hS_U₂ hb⟩) (y := ⟨mvNeg b, hU₁_U₂ hnb₁⟩) rfl]
      _ = mvMul (F ⟨a, hS_U₂ ha⟩) (F ⟨b, hS_U₂ hb⟩) := (mvMul_def _ _).symm
  · intro a ha b hb hab
    have hna₁ : mvNeg a ∈ U₁ := mvNeg_mem_finsetStep (hS.mem_toFinset.mpr ha)
    have himp : mvImp a b ∈ U₂ := by
      rw [mvImp_def]; exact mvAdd_mem_finsetStep hna₁ (hS_U₁ hb)
    rw [hf_on hab, hf_on ha, hf_on hb]
    calc
      F ⟨mvSub a b, hS_U₂ hab⟩ = mvNeg (F ⟨mvImp a b, himp⟩) :=
        hF_neg (mvNeg_mvImp a b).symm
      _ = mvNeg (mvAdd (F ⟨mvNeg a, hU₁_U₂ hna₁⟩) (F ⟨b, hS_U₂ hb⟩)) := by
        rw [hF_add (x := ⟨mvNeg a, hU₁_U₂ hna₁⟩) (y := ⟨b, hS_U₂ hb⟩)
          (w := ⟨mvImp a b, himp⟩) (mvImp_def a b)]
      _ = mvNeg (mvImp (F ⟨a, hS_U₂ ha⟩) (F ⟨b, hS_U₂ hb⟩)) := by
        rw [mvImp_def, hF_neg (x := ⟨a, hS_U₂ ha⟩) (y := ⟨mvNeg a, hU₁_U₂ hna₁⟩) rfl]
      _ = mvSub (F ⟨a, hS_U₂ ha⟩) (F ⟨b, hS_U₂ hb⟩) := mvNeg_mvImp _ _
  · intro a ha b hb _
    rcases hC.2 a b with hle | hle
    · have hfle : mvLe (f a) (f b) := by
        rw [hf_on ha, hf_on hb]; exact (hF_le_iff ⟨a, hS_U₂ ha⟩ ⟨b, hS_U₂ hb⟩).mpr hle
      rw [mvSup_eq_right_of_mvLe hle, mvSup_eq_right_of_mvLe hfle]
    · have hfle : mvLe (f b) (f a) := by
        rw [hf_on ha, hf_on hb]; exact (hF_le_iff ⟨b, hS_U₂ hb⟩ ⟨a, hS_U₂ ha⟩).mpr hle
      rw [mvSup_comm a b, mvSup_eq_right_of_mvLe hle, mvSup_comm (f a) (f b),
        mvSup_eq_right_of_mvLe hfle]
  · intro a ha b hb _
    rcases hC.2 a b with hle | hle
    · have hfle : mvLe (f a) (f b) := by
        rw [hf_on ha, hf_on hb]; exact (hF_le_iff ⟨a, hS_U₂ ha⟩ ⟨b, hS_U₂ hb⟩).mpr hle
      rw [mvInf_eq_left_of_mvLe hle, mvInf_eq_left_of_mvLe hfle]
    · have hfle : mvLe (f b) (f a) := by
        rw [hf_on ha, hf_on hb]; exact (hF_le_iff ⟨b, hS_U₂ hb⟩ ⟨a, hS_U₂ ha⟩).mpr hle
      rw [mvInf_def a b, mvSup_comm, mvInf_def (f a) (f b), mvSup_comm (mvNeg (f a)),
        ← mvInf_def b a, ← mvInf_def (f b) (f a), mvInf_eq_left_of_mvLe hle,
        mvInf_eq_left_of_mvLe hfle]

/-- **Finite Embeddability Property of MV-Chains** (subtype partial-embedding form): every finite
subset `S` of an MV-chain `C` embeds injectively into a finite nontrivial Łukasiewicz chain
`LukasiewiczChain m` (`1 ≤ m`) preserving `mvZero`, `mvOne`, `mvNeg`, `mvAdd`, and `mvImp`
whenever the operands and result belong to `S`. -/
theorem IsMVChain.exists_lukasiewiczChain_partial_embedding {C : Type*} [MVAlgebra C]
    (hC : IsMVChain C) {S : Set C} (hS : S.Finite) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (f : S → LukasiewiczChain m),
      Function.Injective f ∧
      (∀ h0 : mvZero ∈ S, f ⟨mvZero, h0⟩ = mvZero) ∧
      (∀ h1 : mvOne ∈ S, f ⟨mvOne, h1⟩ = mvOne) ∧
      (∀ (a : C) (ha : a ∈ S) (hna : mvNeg a ∈ S),
        f ⟨mvNeg a, hna⟩ = mvNeg (f ⟨a, ha⟩)) ∧
      (∀ (a b : C) (ha : a ∈ S) (hb : b ∈ S) (hab : mvAdd a b ∈ S),
        f ⟨mvAdd a b, hab⟩ = mvAdd (f ⟨a, ha⟩) (f ⟨b, hb⟩)) ∧
      (∀ (a b : C) (ha : a ∈ S) (hb : b ∈ S) (hab : mvImp a b ∈ S),
        f ⟨mvImp a b, hab⟩ = mvImp (f ⟨a, ha⟩) (f ⟨b, hb⟩)) := by
  obtain ⟨m, hm, f, hf, _⟩ := hC.exists_isPartialMVEmbedding_lukasiewiczChain hS
  refine ⟨m, hm, fun x ↦ f x.val,
    fun x y hxy ↦ Subtype.ext (hf.injOn x.property y.property hxy),
    fun h0 ↦ hf.map_mvZero h0,
    fun h1 ↦ hf.map_mvOne h1,
    fun _ ha hna ↦ hf.map_mvNeg ha hna,
    fun _ _ ha hb hab ↦ hf.map_mvAdd ha hb hab,
    fun _ _ ha hb hab ↦ hf.map_mvImp ha hb hab⟩

/-- **Finite Embeddability Property of MV-Chains** (ambient function form): every finite subset
`S` of an MV-chain `C` admits `1 ≤ m` and `f : C → LukasiewiczChain m` injective on `S` and
preserving `mvZero`, `mvOne`, `mvNeg`, `mvAdd`, and `mvImp` on `S`. -/
theorem IsMVChain.exists_lukasiewiczChain_partial_embedding_fun {C : Type*} [MVAlgebra C]
    (hC : IsMVChain C) {S : Set C} (hS : S.Finite) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (f : C → LukasiewiczChain m),
      Set.InjOn f S ∧
      (mvZero ∈ S → f mvZero = mvZero) ∧
      (mvOne ∈ S → f mvOne = mvOne) ∧
      (∀ a ∈ S, mvNeg a ∈ S → f (mvNeg a) = mvNeg (f a)) ∧
      (∀ a ∈ S, ∀ b ∈ S, mvAdd a b ∈ S → f (mvAdd a b) = mvAdd (f a) (f b)) ∧
      (∀ a ∈ S, ∀ b ∈ S, mvImp a b ∈ S → f (mvImp a b) = mvImp (f a) (f b)) := by
  obtain ⟨m, hm, f, hf, _⟩ := hC.exists_isPartialMVEmbedding_lukasiewiczChain hS
  exact ⟨m, hm, f, hf.injOn, hf.map_mvZero, hf.map_mvOne, fun _ ha hna ↦ hf.map_mvNeg ha hna,
    fun _ ha _ hb hab ↦ hf.map_mvAdd ha hb hab, fun _ ha _ hb hab ↦ hf.map_mvImp ha hb hab⟩

/-- `Finset` specialization of `IsMVChain.exists_isPartialMVEmbedding_lukasiewiczChain`. -/
theorem IsMVChain.exists_lukasiewiczChain_partial_embedding_finset {C : Type*} [MVAlgebra C]
    (hC : IsMVChain C) (S : Finset C) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (f : C → LukasiewiczChain m),
      IsPartialMVEmbedding (S : Set C) f := by
  obtain ⟨m, hm, f, hf, _⟩ := hC.exists_isPartialMVEmbedding_lukasiewiczChain S.finite_toSet
  exact ⟨m, hm, f, hf⟩

end FiniteEmbeddability

end MVAlgebra

/-! ### Section 4: Finite Quasi-Equational Completeness and Non-Archimedean Witnesses -/

namespace MVTerm

private def subtermList {V : Type*} : MVTerm V → List (MVTerm V)
  | .var x => [.var x]
  | .zero => [.zero]
  | .neg t => .neg t :: subtermList t
  | .add t₁ t₂ => .add t₁ t₂ :: (subtermList t₁ ++ subtermList t₂)

private lemma self_mem_subtermList {V : Type*} (t : MVTerm V) : t ∈ subtermList t := by
  cases t <;> simp [subtermList]

private lemma map_eval_of_isPartialMVEmbedding {V A B : Type*} [MVAlgebra A] [MVAlgebra B]
    {S : Set A} {f : A → B} (hf : MVAlgebra.IsPartialMVEmbedding S f)
    (v : V → A) (t : MVTerm V) (ht : ∀ u ∈ subtermList t, u.eval v ∈ S) :
    f (t.eval v) = t.eval (f ∘ v) := by
  induction t with
  | var x => rfl
  | zero =>
    rw [eval_zero, eval_zero]
    exact hf.map_mvZero (ht .zero (List.mem_singleton.mpr rfl))
  | neg u ih =>
    have hu : u.eval v ∈ S := ht u (List.mem_cons_of_mem _ (self_mem_subtermList u))
    have hnu : (MVTerm.neg u).eval v ∈ S := ht (.neg u) List.mem_cons_self
    rw [eval_neg] at hnu ⊢
    rw [eval_neg, hf.map_mvNeg hu hnu,
      ih fun w hw ↦ ht w (List.mem_cons_of_mem _ hw)]
  | add u₁ u₂ ih₁ ih₂ =>
    have hu₁ : u₁.eval v ∈ S :=
      ht u₁ (List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subtermList u₁)))
    have hu₂ : u₂.eval v ∈ S :=
      ht u₂ (List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subtermList u₂)))
    have hadd : (MVTerm.add u₁ u₂).eval v ∈ S := ht (.add u₁ u₂) List.mem_cons_self
    rw [eval_add] at hadd ⊢
    rw [eval_add, hf.map_mvAdd hu₁ hu₂ hadd,
      ih₁ fun w hw ↦ ht w (List.mem_cons_of_mem _ (List.mem_append_left _ hw)),
      ih₂ fun w hw ↦ ht w (List.mem_cons_of_mem _ (List.mem_append_right _ hw))]

/-- **Finite Łukasiewicz Chain Quasi-Equational Completeness for MV-Chains**: if a finite
quasi-identity `(∀ (p, q) ∈ hyps, p = q) → t = s` holds in every nontrivial finite Łukasiewicz
chain `LukasiewiczChain m` (`1 ≤ m`), then it holds in every MV-chain `C`. -/
theorem eval_eq_of_lukasiewiczChain_quasiIdentity {V C : Type*} [MVAlgebra C]
    (hC : MVAlgebra.IsMVChain C) (hyps : List (MVTerm V × MVTerm V)) (t s : MVTerm V)
    (hfin : ∀ (m : ℕ), 1 ≤ m → ∀ w : V → MVAlgebra.LukasiewiczChain m,
      (∀ pq ∈ hyps, pq.1.eval w = pq.2.eval w) → t.eval w = s.eval w)
    (v : V → C) (hv : ∀ pq ∈ hyps, pq.1.eval v = pq.2.eval v) :
    t.eval v = s.eval v := by
  classical
  let allTerms : List (MVTerm V) :=
    subtermList t ++ subtermList s ++
      hyps.flatMap fun pq ↦ subtermList pq.1 ++ subtermList pq.2
  let S : Set C := {x : C | ∃ u ∈ allTerms, u.eval v = x}
  have hS : S.Finite := (allTerms.map fun u ↦ u.eval v).toFinset.finite_toSet.subset fun x hx ↦ by
    obtain ⟨u, hu, rfl⟩ := hx
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩))
  obtain ⟨m, hm, f, hf, _⟩ := hC.exists_isPartialMVEmbedding_lukasiewiczChain hS
  have hsub_t : ∀ u ∈ subtermList t, u.eval v ∈ S := fun u hu ↦
    ⟨u, List.mem_append_left _ (List.mem_append_left _ hu), rfl⟩
  have hsub_s : ∀ u ∈ subtermList s, u.eval v ∈ S := fun u hu ↦
    ⟨u, List.mem_append_left _ (List.mem_append_right _ hu), rfl⟩
  have hhyp_f : ∀ pq ∈ hyps, pq.1.eval (f ∘ v) = pq.2.eval (f ∘ v) := by
    intro pq hpq
    have h1 : ∀ u ∈ subtermList pq.1, u.eval v ∈ S := fun u hu ↦
      ⟨u, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨pq, hpq, List.mem_append_left _ hu⟩), rfl⟩
    have h2 : ∀ u ∈ subtermList pq.2, u.eval v ∈ S := fun u hu ↦
      ⟨u, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨pq, hpq, List.mem_append_right _ hu⟩), rfl⟩
    rw [← map_eval_of_isPartialMVEmbedding hf v pq.1 h1,
      ← map_eval_of_isPartialMVEmbedding hf v pq.2 h2, hv pq hpq]
  have hts_f : f (t.eval v) = f (s.eval v) := by
    rw [map_eval_of_isPartialMVEmbedding hf v t hsub_t,
      map_eval_of_isPartialMVEmbedding hf v s hsub_s]
    exact hfin m hm (f ∘ v) hhyp_f
  exact hf.injOn (hsub_t t (self_mem_subtermList t)) (hsub_s s (self_mem_subtermList s)) hts_f

universe u in
/-- **Finite Łukasiewicz Chain Equational Completeness**: an `MVTerm` equation `t = s` holds in
all MV-algebras in `Type u` if and only if it holds in all finite nontrivial Łukasiewicz chains
`LukasiewiczChain m` (`1 ≤ m`). -/
theorem forall_eval_eq_iff_lukasiewiczChain {V : Type*} (t s : MVTerm V) :
    (∀ (A : Type u) [MVAlgebra A] (v : V → A), t.eval v = s.eval v) ↔
      (∀ (m : ℕ), 1 ≤ m → ∀ v : V → MVAlgebra.LukasiewiczChain m, t.eval v = s.eval v) := by
  rw [forall_eval_eq_iff_chains]
  refine ⟨fun h m hm v ↦ ?_,
    fun h A _ hchain v ↦ eval_eq_of_lukasiewiczChain_quasiIdentity hchain [] t s
      (fun m hm w _ ↦ h m hm w) v (by simp)⟩
  have : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  have hlift := h (ULift.{u} (MVAlgebra.LukasiewiczChain m))
    (ULift.isMVChain_iff.mpr (MVAlgebra.isMVChain_lukasiewiczChain m))
    (ULift.mvHomUp.{u} (MVAlgebra.LukasiewiczChain m) ∘ v)
  rw [← MVHom.map_eval (ULift.mvHomUp.{u} _), ← MVHom.map_eval (ULift.mvHomUp.{u} _)] at hlift
  exact congrArg ULift.down hlift

end MVTerm

namespace MVAlgebra.ChangChain

/-- Intended-domain non-vacuity witness: although `ChangChain` is non-Archimedean (admitting no
global homomorphism into `unitInterval` or any `LukasiewiczChain m`), its finite infinitesimal
configuration `{mvZero, eps, mvAdd eps eps, mvNeg eps, mvOne}` embeds via a strong partial
MV-embedding into a finite Łukasiewicz chain `LukasiewiczChain m` (`1 ≤ m`). -/
theorem exists_lukasiewiczChain_partial_embedding_eps :
    ∃ (m : ℕ) (_ : 1 ≤ m) (f : ChangChain → LukasiewiczChain m),
      IsPartialMVEmbedding ({mvZero, eps, mvAdd eps eps, mvNeg eps, mvOne} : Set ChangChain) f ∧
      f eps ≠ mvZero ∧ f (mvAdd eps eps) = mvAdd (f eps) (f eps) ∧
      f (mvNeg eps) = mvNeg (f eps) := by
  let S : Set ChangChain := {mvZero, eps, mvAdd eps eps, mvNeg eps, mvOne}
  have hS : S.Finite := by simp [S]
  obtain ⟨m, hm, f, hf, _⟩ := isMVChain.exists_isPartialMVEmbedding_lukasiewiczChain hS
  have h0 : mvZero ∈ S := by simp [S]
  have heps : eps ∈ S := by simp [S]
  have h2eps : mvAdd eps eps ∈ S := by simp [S]
  have hneps : mvNeg eps ∈ S := by simp [S]
  refine ⟨m, hm, f, hf, ?_, hf.map_mvAdd heps heps h2eps, hf.map_mvNeg heps hneps⟩
  intro hfeps
  rw [← hf.map_mvZero h0] at hfeps
  exact eps_ne_mvZero (hf.injOn heps h0 hfeps)

end MVAlgebra.ChangChain
