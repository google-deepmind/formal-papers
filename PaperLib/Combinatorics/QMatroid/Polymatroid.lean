module

public import PaperLib.Combinatorics.QMatroid.CyclicFlat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Defs

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Q-Polymatroids: Real Rank Axioms, Denominators, Closure, and Q-Matroid Embedding

Real-valued $q$-rank functions (`Combinatorics.IsQRankFunction`) and $q$-polymatroids
(`Combinatorics.QPolymatroid`) on `Submodule F E` over a division ring `F`: convex combinations,
rationality and principal denominators, strong and $\mu$-independence, flats, closure, cyclic
spaces, cyclic flats, fullness, equivalences, `QMatroid.toQPolymatroid`, and binary witnesses.

## Main declarations

- `Combinatorics.IsQRankFunction`, `Combinatorics.QPolymatroid`, `Combinatorics.QPolymatroid.rank`,
  `Combinatorics.QPolymatroid.convComb`, `Combinatorics.QPolymatroid.finConvComb`.
- `Combinatorics.QPolymatroid.IsRational`, `Combinatorics.QPolymatroid.IsDenominator`,
  `Combinatorics.QPolymatroid.IsPrincipalDenominator`, `Combinatorics.QPolymatroid.IsStrongIndep`,
  `Combinatorics.QPolymatroid.IsMuIndep`, `Combinatorics.QPolymatroid.IsMuCircuit`,
  `Combinatorics.QPolymatroid.IsMuLoop`.
- `Combinatorics.QPolymatroid.IsFlat`, `Combinatorics.QPolymatroid.closure`,
  `Combinatorics.QPolymatroid.closureOperator`, `Combinatorics.QPolymatroid.IsCyclic`,
  `Combinatorics.QPolymatroid.IsCyclicFlat`, `Combinatorics.QPolymatroid.IsFull`,
  `Combinatorics.QPolymatroid.Equiv`, `Combinatorics.QPolymatroid.LatticeEquiv`.
- `QMatroid.toQPolymatroid`, `QMatroid.existsUnique_toQPolymatroid_eq`,
  `QMatroid.halfUniformFreeZMod2`.

## References

* Gianira N. Alfarano, Sebastian Degen, *The polytope of all $q$-rank functions*,
  arXiv:2505.08018 (2025) (source licensed under CC BY 4.0).
-/

public section

open Submodule

private lemma exists_isCompl_within_subspace {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] {A B : Submodule F E} (hAB : A ≤ B) :
    ∃ C : Submodule F E, C ≤ B ∧ A ⊓ C = ⊥ ∧ A ⊔ C = B := by
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (A.comap B.subtype)
  refine ⟨C'.map B.subtype, map_subtype_le B C', eq_bot_iff.mpr fun x ⟨hxA, hxC⟩ ↦ ?_,
    le_antisymm (sup_le hAB (map_subtype_le B C')) fun x hxB ↦ ?_⟩
  · rcases mem_map.mp hxC with ⟨⟨y, hyB⟩, hyC', rfl⟩
    have hm : (⟨y, hyB⟩ : B) ∈ A.comap B.subtype ⊓ C' := ⟨hxA, hyC'⟩
    rw [hC'.inf_eq_bot, Submodule.mem_bot] at hm; exact congrArg Subtype.val hm
  · rcases mem_sup.mp (hC'.sup_eq_top ▸ Submodule.mem_top :
      (⟨x, hxB⟩ : B) ∈ A.comap B.subtype ⊔ C') with ⟨⟨a, _⟩, ha, ⟨c, _⟩, hc, hsum⟩
    have hsum' : a + c = x := congrArg Subtype.val hsum; rw [← hsum']
    exact add_mem (mem_sup_left ha) (mem_sup_right (mem_map_of_mem hc))

namespace Combinatorics

/-! ### 1. Real Q-Rank Functions and Convexity -/

section QRankFunction
variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E]

/-- Real-valued $q$-rank function predicate on `Submodule F E`. -/
def IsQRankFunction (ρ : Submodule F E → ℝ) : Prop :=
  (∀ A : Submodule F E, 0 ≤ ρ A ∧ ρ A ≤ Module.finrank F A) ∧
    Monotone ρ ∧ (∀ A B : Submodule F E, ρ (A ⊓ B) + ρ (A ⊔ B) ≤ ρ A + ρ B)

theorem isQRankFunction_def (ρ : Submodule F E → ℝ) :
    IsQRankFunction ρ ↔ (∀ A : Submodule F E, 0 ≤ ρ A ∧ ρ A ≤ Module.finrank F A) ∧
      Monotone ρ ∧ (∀ A B : Submodule F E, ρ (A ⊓ B) + ρ (A ⊔ B) ≤ ρ A + ρ B) := Iff.rfl

theorem isQRankFunction_iff {ρ : Submodule F E → ℝ} :
    IsQRankFunction ρ ↔ (∀ A : Submodule F E, 0 ≤ ρ A ∧ ρ A ≤ Module.finrank F A) ∧
      Monotone ρ ∧ (∀ A B : Submodule F E, ρ (A ⊓ B) + ρ (A ⊔ B) ≤ ρ A + ρ B) := Iff.rfl

theorem IsQRankFunction.rk_bot {ρ : Submodule F E → ℝ} (h : IsQRankFunction ρ) : ρ ⊥ = 0 := by
  have hle := (h.1 ⊥).2; rw [finrank_bot, Nat.cast_zero] at hle; linarith [(h.1 ⊥).1]

theorem IsQRankFunction.convex_combo {ρ₁ ρ₂ : Submodule F E → ℝ}
    (h₁ : IsQRankFunction ρ₁) (h₂ : IsQRankFunction ρ₂) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsQRankFunction (fun A ↦ t * ρ₁ A + (1 - t) * ρ₂ A) := by
  have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨fun A ↦ ⟨add_nonneg (mul_nonneg ht0 (h₁.1 A).1) (mul_nonneg ht1' (h₂.1 A).1), ?_⟩,
    fun _ _ hAB ↦ add_le_add (mul_le_mul_of_nonneg_left (h₁.2.1 hAB) ht0)
      (mul_le_mul_of_nonneg_left (h₂.2.1 hAB) ht1'), fun A B ↦ ?_⟩
  · nlinarith [(h₁.1 A).2, (h₂.1 A).2]
  · nlinarith [h₁.2.2 A B, h₂.2.2 A B]

theorem IsQRankFunction.finset_sum {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    {ρ : ι → Submodule F E → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hρ : ∀ i ∈ s, IsQRankFunction (ρ i)) :
    IsQRankFunction (fun A ↦ ∑ i ∈ s, w i * ρ i A) := by
  refine ⟨fun A ↦ ⟨Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) ((hρ i hi).1 A).1, ?_⟩,
    fun _ _ hAB ↦ Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left ((hρ i hi).2.1 hAB) (hw i hi), fun A B ↦ ?_⟩
  · calc ∑ i ∈ s, w i * ρ i A
        ≤ ∑ i ∈ s, w i * (Module.finrank F A : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ((hρ i hi).1 A).2 (hw i hi)
      _ = Module.finrank F A := by rw [← Finset.sum_mul, hsum, one_mul]
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ by
      have h := mul_le_mul_of_nonneg_left ((hρ i hi).2.2 A B) (hw i hi); linarith
end QRankFunction

/-! ### 2. Q-Polymatroid Carrier, Rank Bounds, and Convex Combinations -/

/-- A $q$-polymatroid on a finite-dimensional left vector space `E` over a division ring `F`. -/
@[ext]
structure QPolymatroid (F E : Type*) [DivisionRing F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] where
  /-- The real-valued rank function on `Submodule F E`. -/
  rk : Submodule F E → ℝ
  /-- (R1a) Nonnegativity: every subspace has nonnegative rank. -/
  rk_nonneg : ∀ V : Submodule F E, 0 ≤ rk V
  /-- (R1b) Dimension-boundedness: every subspace has rank at most its dimension over `F`. -/
  rk_le_finrank : ∀ V : Submodule F E, rk V ≤ Module.finrank F V
  /-- (R2) Monotonicity: subspace inclusion preserves rank inequalities. -/
  rk_mono : Monotone rk
  /-- (R3) Submodularity: `rk (V ⊓ W) + rk (V ⊔ W) ≤ rk V + rk W`. -/
  rk_submodular : ∀ V W : Submodule F E, rk (V ⊓ W) + rk (V ⊔ W) ≤ rk V + rk W

namespace QPolymatroid

section CoreTheory
variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

theorem ext_rk {M₁ M₂ : QPolymatroid F E} (h : ∀ V : Submodule F E, M₁.rk V = M₂.rk V) :
    M₁ = M₂ := QPolymatroid.ext (funext h)

theorem isQRankFunction_rk (M : QPolymatroid F E) : IsQRankFunction M.rk :=
  ⟨fun V ↦ ⟨M.rk_nonneg V, M.rk_le_finrank V⟩, M.rk_mono, M.rk_submodular⟩

/-- Bundle a $q$-rank function `ρ` into a `QPolymatroid F E`. -/
def ofIsQRankFunction (ρ : Submodule F E → ℝ) (h : IsQRankFunction ρ) : QPolymatroid F E :=
  ⟨ρ, fun V ↦ (h.1 V).1, fun V ↦ (h.1 V).2, h.2.1, h.2.2⟩

@[simp] theorem ofIsQRankFunction_rk_apply (ρ : Submodule F E → ℝ) (h : IsQRankFunction ρ)
    (V : Submodule F E) : (ofIsQRankFunction ρ h).rk V = ρ V := by rfl

/-- Ambient rank of a $q$-polymatroid `M`, equal to `M.rk ⊤`. -/
def rank (M : QPolymatroid F E) : ℝ := M.rk ⊤

theorem rank_def (M : QPolymatroid F E) : M.rank = M.rk ⊤ := by rfl

@[simp] theorem rk_bot (M : QPolymatroid F E) : M.rk ⊥ = 0 := M.isQRankFunction_rk.rk_bot

@[simp] theorem rk_top (M : QPolymatroid F E) : M.rk ⊤ = M.rank := by rfl

theorem rk_le_rank (M : QPolymatroid F E) (V : Submodule F E) : M.rk V ≤ M.rank := M.rk_mono le_top

theorem rank_nonneg (M : QPolymatroid F E) : 0 ≤ M.rank := M.rk_nonneg ⊤

theorem rank_le_finrank (M : QPolymatroid F E) : M.rank ≤ Module.finrank F E := by
  have h := M.rk_le_finrank ⊤; rwa [finrank_top] at h

theorem rk_sup_le_add (M : QPolymatroid F E) (V W : Submodule F E) :
    M.rk (V ⊔ W) ≤ M.rk V + M.rk W := by linarith [M.rk_submodular V W, M.rk_nonneg (V ⊓ W)]

omit [FiniteDimensional F E] in
private lemma finrank_span_singleton_le_one (x : E) : Module.finrank F (F ∙ x) ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; rw [span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
  · exact (finrank_span_singleton hx).le

theorem rk_sup_span_singleton_le (M : QPolymatroid F E) (V : Submodule F E) (x : E) :
    M.rk (V ⊔ F ∙ x) ≤ M.rk V + 1 := by
  have h : (Module.finrank F (F ∙ x) : ℝ) ≤ 1 := by exact_mod_cast finrank_span_singleton_le_one x
  linarith [M.rk_sup_le_add V (F ∙ x), M.rk_le_finrank (F ∙ x)]

theorem rk_sup_of_le (M : QPolymatroid F E) {W V U : Submodule F E}
    (hWV : W ≤ V) (hU : M.rk (W ⊔ U) = M.rk W) : M.rk (V ⊔ U) = M.rk V := by
  have hsub := M.rk_submodular V (W ⊔ U); rw [← sup_assoc, sup_eq_left.mpr hWV] at hsub
  linarith [M.rk_mono (le_inf hWV le_sup_left : W ≤ V ⊓ (W ⊔ U)),
    M.rk_mono (le_sup_left : V ≤ V ⊔ U)]

private lemma rk_sup_eq_of_forall_mem_aux (M : QPolymatroid F E) {V : Submodule F E} :
    ∀ n (W : Submodule F E), Module.finrank F W = n →
      (∀ w ∈ W, M.rk (V ⊔ F ∙ w) = M.rk V) → M.rk (V ⊔ W) = M.rk V
  | 0, W, hn, _ => by rw [finrank_eq_zero.mp hn, sup_bot_eq]
  | n + 1, W, hn, h => by
    obtain ⟨W', hW'W, hdimW'⟩ :=
      Submodule.exists_le_and_finrank_eq W (by omega : n ≤ Module.finrank F W)
    obtain ⟨w, hwW, hwW'⟩ := not_le_iff_exists_mem_notMem.mp
      (fun hle : W ≤ W' ↦ by have := Submodule.finrank_mono hle; omega)
    have hsup := Submodule.sup_span_singleton_eq_of_le_of_finrank_eq hW'W hwW hwW' (by omega)
    have hW' := rk_sup_eq_of_forall_mem_aux M n W' hdimW' fun u hu ↦ h u (hW'W hu)
    have hsub := M.rk_submodular (V ⊔ W') (V ⊔ F ∙ w)
    rw [sup_sup_sup_comm, sup_idem, hsup] at hsub
    linarith [h w hwW, M.rk_mono (le_inf le_sup_left le_sup_left : V ≤ (V ⊔ W') ⊓ (V ⊔ F ∙ w)),
      M.rk_mono (le_sup_left : V ≤ V ⊔ W)]

theorem rk_sup_eq_of_forall_mem (M : QPolymatroid F E) {V W : Submodule F E}
    (h : ∀ w ∈ W, M.rk (V ⊔ F ∙ w) = M.rk V) : M.rk (V ⊔ W) = M.rk V :=
  rk_sup_eq_of_forall_mem_aux M (Module.finrank F W) W rfl h

/-- Binary convex combination `t • M₁ + (1 - t) • M₂` of two $q$-polymatroids. -/
noncomputable def convComb (M₁ M₂ : QPolymatroid F E) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    QPolymatroid F E :=
  ofIsQRankFunction _ (M₁.isQRankFunction_rk.convex_combo M₂.isQRankFunction_rk ht0 ht1)

@[simp] theorem convComb_rk_apply (M₁ M₂ : QPolymatroid F E) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (X : Submodule F E) :
    (M₁.convComb M₂ t ht0 ht1).rk X = t * M₁.rk X + (1 - t) * M₂.rk X := by rfl

theorem convComb_rank (M₁ M₂ : QPolymatroid F E) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (M₁.convComb M₂ t ht0 ht1).rank = t * M₁.rank + (1 - t) * M₂.rank := by rfl

theorem convComb_symm (M₁ M₂ : QPolymatroid F E) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    M₁.convComb M₂ t ht0 ht1 = M₂.convComb M₁ (1 - t) (by linarith) (by linarith) :=
  ext_rk fun X ↦ by simp only [convComb_rk_apply]; ring

/-- Finite convex combination `∑ i ∈ s, w i • M i` of $q$-polymatroids. -/
noncomputable def finConvComb {ι : Type*} (s : Finset ι) (w : ι → ℝ) (M : ι → QPolymatroid F E)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) : QPolymatroid F E :=
  ofIsQRankFunction _ (IsQRankFunction.finset_sum hw hsum fun i _ ↦ (M i).isQRankFunction_rk)

@[simp] theorem finConvComb_rk_apply {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (M : ι → QPolymatroid F E) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (X : Submodule F E) :
    (finConvComb s w M hw hsum).rk X = ∑ i ∈ s, w i * (M i).rk X := by rfl

theorem finConvComb_rank {ι : Type*} (s : Finset ι) (w : ι → ℝ) (M : ι → QPolymatroid F E)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    (finConvComb s w M hw hsum).rank = ∑ i ∈ s, w i * (M i).rank := by rfl

/-! ### 3. Rationality, Denominators, and Fractional Independence -/

/-- A $q$-polymatroid `M` is rational if all subspace ranks lie in `ℚ`. -/
def IsRational (M : QPolymatroid F E) : Prop := ∃ r : Submodule F E → ℚ, ∀ X, M.rk X = r X

theorem isRational_def (M : QPolymatroid F E) :
    M.IsRational ↔ ∃ r : Submodule F E → ℚ, ∀ X, M.rk X = r X := Iff.rfl

/-- A rational `μ` is a denominator of `M` if `0 < μ` and `μ * M.rk X ∈ ℕ` for every `X`. -/
def IsDenominator (M : QPolymatroid F E) (μ : ℚ) : Prop :=
  0 < μ ∧ ∀ X : Submodule F E, ∃ k : ℕ, (μ : ℝ) * M.rk X = k

theorem isDenominator_def (M : QPolymatroid F E) (μ : ℚ) :
    M.IsDenominator μ ↔ 0 < μ ∧ ∀ X : Submodule F E, ∃ k : ℕ, (μ : ℝ) * M.rk X = k := Iff.rfl

@[simp] theorem isDenominator_one_iff (M : QPolymatroid F E) :
    M.IsDenominator 1 ↔ ∀ X : Submodule F E, ∃ k : ℕ, M.rk X = k := by simp [isDenominator_def]

/-- A rational `μ` is the principal denominator of `M` if it is the least denominator of `M`. -/
def IsPrincipalDenominator (M : QPolymatroid F E) (μ : ℚ) : Prop :=
  IsLeast {ν : ℚ | M.IsDenominator ν} μ

theorem isPrincipalDenominator_def (M : QPolymatroid F E) (μ : ℚ) :
    M.IsPrincipalDenominator μ ↔ IsLeast {ν : ℚ | M.IsDenominator ν} μ := Iff.rfl

theorem IsPrincipalDenominator.isDenominator {M : QPolymatroid F E} {μ : ℚ}
    (h : M.IsPrincipalDenominator μ) : M.IsDenominator μ := h.1

theorem IsPrincipalDenominator.unique {M : QPolymatroid F E} {μ ν : ℚ}
    (hμ : M.IsPrincipalDenominator μ) (hν : M.IsPrincipalDenominator ν) : μ = ν :=
  IsLeast.unique hμ hν

theorem IsDenominator.isRational {M : QPolymatroid F E} {μ : ℚ} (hμ : M.IsDenominator μ) :
    M.IsRational := by
  choose k hk using hμ.2; have hμ0 : (μ : ℝ) ≠ 0 := by exact_mod_cast hμ.1.ne'
  exact ⟨fun X ↦ (k X : ℚ) / μ, fun X ↦ by
    rw [Rat.cast_div, Rat.cast_natCast, ← hk X, mul_div_cancel_left₀ _ hμ0]⟩

theorem isRational_iff_exists_isDenominator [Finite F] (M : QPolymatroid F E) :
    M.IsRational ↔ ∃ μ : ℚ, M.IsDenominator μ := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨_, hμ⟩ ↦ hμ.isRational⟩
  classical
  have : Finite E := Module.finite_of_finite F
  let _ : Fintype (Submodule F E) := Fintype.ofFinite (Submodule F E)
  set D : ℕ := ∏ X : Submodule F E, (r X).den with hDdef
  refine ⟨(D : ℚ), by exact_mod_cast Finset.prod_pos fun X _ ↦ (r X).den_pos, fun X ↦ ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun Y : Submodule F E ↦ (r Y).den) (Finset.mem_univ X)
  rw [← hDdef] at hm
  have hr0 : 0 ≤ r X := by exact_mod_cast (hr X ▸ M.rk_nonneg X : (0 : ℝ) ≤ (r X : ℝ))
  have hnat : (((r X).num.toNat * m : ℕ) : ℤ) = (r X).num * (m : ℤ) := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr0)]
  have hq : (D : ℚ) * r X = (((r X).num.toNat * m : ℕ) : ℚ) := by
    calc (D : ℚ) * r X = ((r X).den * r X) * (m : ℚ) := by rw [hm, Nat.cast_mul]; ring
      _ = (((r X).num * (m : ℤ) : ℤ) : ℚ) := by rw [Rat.den_mul_eq_num]; push_cast; rfl
      _ = (((r X).num.toNat * m : ℕ) : ℚ) := by rw [← hnat, Int.cast_natCast]
  exact ⟨(r X).num.toNat * m, by rw [hr X, ← Rat.cast_mul, hq, Rat.cast_natCast]⟩

/-- Strong independence in a $q$-polymatroid: `M.rk I = Module.finrank F I`. -/
def IsStrongIndep (M : QPolymatroid F E) (I : Submodule F E) : Prop := M.rk I = Module.finrank F I

theorem isStrongIndep_def (M : QPolymatroid F E) (I : Submodule F E) :
    M.IsStrongIndep I ↔ M.rk I = Module.finrank F I := Iff.rfl

@[simp] theorem isStrongIndep_bot (M : QPolymatroid F E) : M.IsStrongIndep ⊥ := by
  rw [isStrongIndep_def, M.rk_bot, finrank_bot, Nat.cast_zero]

theorem IsStrongIndep.mono {M : QPolymatroid F E} {I J : Submodule F E}
    (hI : M.IsStrongIndep I) (hJI : J ≤ I) : M.IsStrongIndep J := by
  obtain ⟨W, _, hinf, hsup⟩ := exists_isCompl_within_subspace hJI
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq J W
  rw [hsup, hinf, finrank_bot, add_zero] at hdim
  have hdimR : (Module.finrank F I : ℝ) = (Module.finrank F J : ℝ) + (Module.finrank F W : ℝ) := by
    exact_mod_cast hdim
  have hsub := M.rk_submodular J W; rw [hinf, hsup, M.rk_bot, zero_add, hI, hdimR] at hsub
  exact le_antisymm (M.rk_le_finrank J) (by linarith [M.rk_le_finrank W])

theorem IsDenominator.exists_nat_of_exists_isStrongIndep {M : QPolymatroid F E} {μ : ℚ}
    (hμ : M.IsDenominator μ)
    (hex : ∃ x : Submodule F E, Module.finrank F x = 1 ∧ M.IsStrongIndep x) :
    ∃ m : ℕ, 1 ≤ m ∧ μ = m := by
  obtain ⟨x, hxdim, hxind⟩ := hex; obtain ⟨m, hm⟩ := hμ.2 x
  rw [hxind, hxdim, Nat.cast_one, mul_one] at hm
  have hμeq : μ = (m : ℚ) := Rat.cast_injective (α := ℝ) (hm.trans (Rat.cast_natCast m).symm)
  exact ⟨m, by exact_mod_cast (hμeq ▸ hμ.1 : (0 : ℚ) < (m : ℚ)), hμeq⟩

theorem IsDenominator.den_eq_one_of_exists_isStrongIndep {M : QPolymatroid F E} {μ : ℚ}
    (hμ : M.IsDenominator μ)
    (hex : ∃ x : Submodule F E, Module.finrank F x = 1 ∧ M.IsStrongIndep x) : μ.den = 1 := by
  obtain ⟨m, _, rfl⟩ := hμ.exists_nat_of_exists_isStrongIndep hex; exact Rat.den_natCast m

/-- Fractional `μ`-independence: every `J ≤ I` satisfies `(finrank F J) / μ ≤ M.rk J`. -/
def IsMuIndep (M : QPolymatroid F E) (μ : ℚ) (I : Submodule F E) : Prop :=
  ∀ J ≤ I, (Module.finrank F J : ℝ) / (μ : ℝ) ≤ M.rk J

theorem isMuIndep_def (M : QPolymatroid F E) (μ : ℚ) (I : Submodule F E) :
    M.IsMuIndep μ I ↔ ∀ J ≤ I, (Module.finrank F J : ℝ) / (μ : ℝ) ≤ M.rk J := Iff.rfl

/-- Fractional `μ`-dependence: negation of `IsMuIndep μ`. -/
def IsMuDep (M : QPolymatroid F E) (μ : ℚ) (I : Submodule F E) : Prop := ¬ M.IsMuIndep μ I

theorem isMuDep_def (M : QPolymatroid F E) (μ : ℚ) (I : Submodule F E) :
    M.IsMuDep μ I ↔ ¬ M.IsMuIndep μ I := Iff.rfl

/-- A `μ`-circuit of `M` is an inclusion-minimal `μ`-dependent subspace. -/
def IsMuCircuit (M : QPolymatroid F E) (μ : ℚ) (C : Submodule F E) : Prop :=
  M.IsMuDep μ C ∧ ∀ J < C, M.IsMuIndep μ J

theorem isMuCircuit_def (M : QPolymatroid F E) (μ : ℚ) (C : Submodule F E) :
    M.IsMuCircuit μ C ↔ M.IsMuDep μ C ∧ ∀ J < C, M.IsMuIndep μ J := Iff.rfl

/-- A `μ`-loop of `M` is a `1`-dimensional `μ`-dependent subspace. -/
def IsMuLoop (M : QPolymatroid F E) (μ : ℚ) (x : Submodule F E) : Prop :=
  Module.finrank F x = 1 ∧ M.IsMuDep μ x

theorem isMuLoop_def (M : QPolymatroid F E) (μ : ℚ) (x : Submodule F E) :
    M.IsMuLoop μ x ↔ Module.finrank F x = 1 ∧ M.IsMuDep μ x := Iff.rfl

@[simp] theorem isMuIndep_bot (M : QPolymatroid F E) (μ : ℚ) : M.IsMuIndep μ ⊥ := fun J hJ ↦ by
  rw [le_bot_iff.mp hJ, finrank_bot, Nat.cast_zero, zero_div, M.rk_bot]

theorem IsMuIndep.mono {M : QPolymatroid F E} {μ : ℚ} {I J : Submodule F E}
    (hI : M.IsMuIndep μ I) (hJI : J ≤ I) : M.IsMuIndep μ J := fun K hKJ ↦ hI K (hKJ.trans hJI)

theorem IsStrongIndep.isMuIndep {M : QPolymatroid F E} {I : Submodule F E}
    (hI : M.IsStrongIndep I) {μ : ℚ} (hμ : 1 ≤ μ) : M.IsMuIndep μ I := fun J hJI ↦ by
  rw [(hI.mono hJI : M.rk J = Module.finrank F J)]
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hμ)

theorem isMuIndep_one_iff (M : QPolymatroid F E) (I : Submodule F E) :
    M.IsMuIndep 1 I ↔ M.IsStrongIndep I :=
  ⟨fun h ↦ le_antisymm (M.rk_le_finrank I) (by simpa using h I le_rfl), fun h ↦ h.isMuIndep le_rfl⟩

private lemma exists_isMuCircuit_le_aux (M : QPolymatroid F E) (μ : ℚ) :
    ∀ n (V : Submodule F E), Module.finrank F V = n → M.IsMuDep μ V →
      ∃ C ≤ V, M.IsMuCircuit μ C := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V hn hV; by_cases hmin : ∀ J < V, M.IsMuIndep μ J
    · exact ⟨V, le_rfl, hV, hmin⟩
    · push Not at hmin; obtain ⟨J, hJV, hJ⟩ := hmin
      obtain ⟨C, hCJ, hC⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hJV) J rfl hJ
      exact ⟨C, hCJ.trans hJV.le, hC⟩

theorem IsMuDep.exists_isMuCircuit_le {M : QPolymatroid F E} {μ : ℚ} {V : Submodule F E}
    (hV : M.IsMuDep μ V) : ∃ C ≤ V, M.IsMuCircuit μ C :=
  exists_isMuCircuit_le_aux M μ (Module.finrank F V) V rfl hV

theorem IsMuLoop.isMuCircuit {M : QPolymatroid F E} {μ : ℚ} {x : Submodule F E}
    (hx : M.IsMuLoop μ x) : M.IsMuCircuit μ x :=
  ⟨hx.2, fun J hJx ↦ by
    have h0 : Module.finrank F J = 0 := by
      have := hx.1; have := Submodule.finrank_lt_finrank_of_lt hJx; omega
    rw [finrank_eq_zero.mp h0]; exact M.isMuIndep_bot μ⟩

/-! ### 4. Flats, Closure, Cyclic Spaces, and Fullness -/

/-- A subspace `X` is a flat of `M` if adjoining any `1`-dimensional line outside `X` strictly
increases rank. -/
def IsFlat (M : QPolymatroid F E) (X : Submodule F E) : Prop :=
  ∀ v : Submodule F E, Module.finrank F v = 1 → ¬ v ≤ X → M.rk X < M.rk (X ⊔ v)

theorem isFlat_def (M : QPolymatroid F E) (X : Submodule F E) :
    M.IsFlat X ↔
      ∀ v : Submodule F E, Module.finrank F v = 1 → ¬ v ≤ X → M.rk X < M.rk (X ⊔ v) := Iff.rfl

theorem isFlat_iff_forall_gt (M : QPolymatroid F E) (X : Submodule F E) :
    M.IsFlat X ↔ ∀ Y : Submodule F E, X < Y → M.rk X < M.rk Y := by
  refine ⟨fun h Y hXY ↦ ?_, fun h v _ hvX ↦
    h (X ⊔ v) (lt_of_le_not_ge le_sup_left fun hle ↦ hvX (le_sup_right.trans hle))⟩
  obtain ⟨y, hyY, hyX⟩ := not_le_iff_exists_mem_notMem.mp hXY.not_ge
  exact (h (F ∙ y) (finrank_span_singleton fun h0 ↦ hyX (h0 ▸ X.zero_mem))
    fun hle ↦ hyX (hle (mem_span_singleton_self y))).trans_le
    (M.rk_mono (sup_le hXY.le (span_le.mpr (Set.singleton_subset_iff.mpr hyY))))

theorem isFlat_iff_forall_notMem (M : QPolymatroid F E) (X : Submodule F E) :
    M.IsFlat X ↔ ∀ x : E, x ∉ X → M.rk X < M.rk (X ⊔ F ∙ x) := by
  rw [isFlat_iff_forall_gt]
  refine ⟨fun h x hx ↦ h (X ⊔ F ∙ x) (lt_of_le_not_ge le_sup_left fun hle ↦
    hx (hle (mem_sup_right (mem_span_singleton_self x)))), fun h Y hXY ↦ ?_⟩
  obtain ⟨x, hxY, hxX⟩ := not_le_iff_exists_mem_notMem.mp hXY.not_ge
  exact (h x hxX).trans_le
    (M.rk_mono (sup_le hXY.le (span_le.mpr (Set.singleton_subset_iff.mpr hxY))))

@[simp] theorem isFlat_top (M : QPolymatroid F E) : M.IsFlat ⊤ := fun _ _ hv ↦ absurd le_top hv

/-- The set of `1`-dimensional subspaces whose join with `A` preserves `M.rk A`. -/
def clLines (M : QPolymatroid F E) (A : Submodule F E) : Set (Submodule F E) :=
  {x : Submodule F E | Module.finrank F x = 1 ∧ M.rk (A ⊔ x) = M.rk A}

theorem clLines_def (M : QPolymatroid F E) (A : Submodule F E) :
    M.clLines A = {x : Submodule F E | Module.finrank F x = 1 ∧ M.rk (A ⊔ x) = M.rk A} := by rfl

@[simp] theorem mem_clLines_iff (M : QPolymatroid F E) (A x : Submodule F E) :
    x ∈ M.clLines A ↔ Module.finrank F x = 1 ∧ M.rk (A ⊔ x) = M.rk A := Iff.rfl

theorem lines_le_subset_clLines (M : QPolymatroid F E) (A : Submodule F E) :
    {x : Submodule F E | Module.finrank F x = 1 ∧ x ≤ A} ⊆ M.clLines A :=
  fun _ ⟨h1, hxA⟩ ↦ ⟨h1, by rw [sup_eq_left.mpr hxA]⟩

/-- The closure `M.closure A` of `A` in `M`, defined as `sSup (M.clLines A)`. -/
noncomputable def closure (M : QPolymatroid F E) (A : Submodule F E) : Submodule F E :=
  sSup (M.clLines A)

theorem closure_def (M : QPolymatroid F E) (A : Submodule F E) :
    M.closure A = sSup (M.clLines A) := by rfl

private noncomputable def rankClosureSubmodule (M : QPolymatroid F E) (A : Submodule F E) :
    Submodule F E where
  carrier := {a : E | M.rk (A ⊔ F ∙ a) = M.rk A}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hx' : M.rk (A ⊔ F ∙ x) = M.rk A := hx; have hy' : M.rk (A ⊔ F ∙ y) = M.rk A := hy
    have hsum_le : A ⊔ F ∙ (x + y) ≤ (A ⊔ F ∙ x) ⊔ (A ⊔ F ∙ y) :=
      sup_le (le_sup_left.trans le_sup_left) (span_le.mpr (Set.singleton_subset_iff.mpr
        (add_mem (mem_sup_left (mem_sup_right (mem_span_singleton_self x)))
          (mem_sup_right (mem_sup_right (mem_span_singleton_self y))))))
    change M.rk (A ⊔ F ∙ (x + y)) = M.rk A
    linarith [M.rk_submodular (A ⊔ F ∙ x) (A ⊔ F ∙ y),
      M.rk_mono (le_inf le_sup_left le_sup_left : A ≤ (A ⊔ F ∙ x) ⊓ (A ⊔ F ∙ y)),
      M.rk_mono hsum_le, M.rk_mono (le_sup_left : A ≤ A ⊔ F ∙ (x + y))]
  smul_mem' c {x} hx := by
    have hx' : M.rk (A ⊔ F ∙ x) = M.rk A := hx
    have hle : A ⊔ F ∙ (c • x) ≤ A ⊔ F ∙ x := sup_le le_sup_left (span_le.mpr
      (Set.singleton_subset_iff.mpr (mem_sup_right (smul_mem _ c (mem_span_singleton_self x)))))
    change M.rk (A ⊔ F ∙ (c • x)) = M.rk A
    linarith [M.rk_mono hle, M.rk_mono (le_sup_left : A ≤ A ⊔ F ∙ (c • x))]

private lemma closure_eq_rankClosureSubmodule (M : QPolymatroid F E) (A : Submodule F E) :
    M.closure A = rankClosureSubmodule M A := by
  refine le_antisymm (sSup_le fun v ⟨_, hrv⟩ a hav ↦ ?_) fun a ha ↦ ?_
  · have hle : A ⊔ F ∙ a ≤ A ⊔ v :=
      sup_le le_sup_left (span_le.mpr (Set.singleton_subset_iff.mpr (mem_sup_right hav)))
    exact le_antisymm ((M.rk_mono hle).trans_eq hrv) (M.rk_mono le_sup_left)
  · by_cases ha0 : a = 0
    · exact ha0.symm ▸ (M.closure A).zero_mem
    · have hle : F ∙ a ≤ M.closure A :=
        le_sSup (⟨finrank_span_singleton ha0, ha⟩ : (F ∙ a) ∈ M.clLines A)
      exact hle (mem_span_singleton_self a)

@[simp] theorem mem_closure_iff (M : QPolymatroid F E) (A : Submodule F E) (a : E) :
    a ∈ M.closure A ↔ M.rk (A ⊔ F ∙ a) = M.rk A := by rw [closure_eq_rankClosureSubmodule]; rfl

theorem le_closure (M : QPolymatroid F E) (A : Submodule F E) : A ≤ M.closure A := fun a ha ↦ by
  rw [mem_closure_iff, sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr ha))]

theorem closure_mono (M : QPolymatroid F E) : Monotone M.closure := fun A B hAB a ha ↦ by
  rw [mem_closure_iff] at ha ⊢; exact M.rk_sup_of_le hAB ha

@[simp] theorem rk_closure (M : QPolymatroid F E) (A : Submodule F E) :
    M.rk (M.closure A) = M.rk A := by
  have h := M.rk_sup_eq_of_forall_mem (V := A) (W := M.closure A)
    fun a ha ↦ (M.mem_closure_iff A a).mp ha
  rwa [sup_eq_right.mpr (M.le_closure A)] at h

@[simp] theorem closure_idem (M : QPolymatroid F E) (A : Submodule F E) :
    M.closure (M.closure A) = M.closure A := by
  refine le_antisymm (fun a ha ↦ ?_) (M.le_closure _)
  rw [mem_closure_iff, M.rk_closure] at ha; rw [mem_closure_iff]
  linarith [M.rk_mono (sup_le_sup_right (M.le_closure A) (F ∙ a)),
    M.rk_mono (le_sup_left : A ≤ A ⊔ F ∙ a)]

theorem isFlat_iff_clLines_eq (M : QPolymatroid F E) (U : Submodule F E) :
    M.IsFlat U ↔ M.clLines U = {x : Submodule F E | Module.finrank F x = 1 ∧ x ≤ U} := by
  refine ⟨fun h ↦ Set.Subset.antisymm (fun x ⟨hx1, hrx⟩ ↦ ⟨hx1, ?_⟩)
    (M.lines_le_subset_clLines U), fun heq v hv1 hvU ↦ ?_⟩
  · by_contra hxU; linarith [h x hx1 hxU]
  · refine lt_of_le_of_ne (M.rk_mono le_sup_left) fun hrev ↦ hvU ?_
    have hvmem : v ∈ M.clLines U := ⟨hv1, hrev.symm⟩; rw [heq] at hvmem; exact hvmem.2

theorem isFlat_iff_closure_eq (M : QPolymatroid F E) (U : Submodule F E) :
    M.IsFlat U ↔ M.closure U = U := by
  rw [isFlat_iff_forall_notMem]
  refine ⟨fun h ↦ le_antisymm (fun a ha ↦ ?_) (M.le_closure U), fun h a ha ↦ ?_⟩
  · by_contra haU; rw [mem_closure_iff] at ha; linarith [h a haU]
  · refine lt_of_le_of_ne (M.rk_mono le_sup_left) fun hrev ↦ ha ?_
    rw [← h, mem_closure_iff]; exact hrev.symm

@[simp] theorem isFlat_closure (M : QPolymatroid F E) (A : Submodule F E) :
    M.IsFlat (M.closure A) := (M.isFlat_iff_closure_eq _).mpr (M.closure_idem A)

/-- Bundled `ClosureOperator` on `Submodule F E` induced by `M.closure`. -/
noncomputable def closureOperator (M : QPolymatroid F E) : ClosureOperator (Submodule F E) :=
  ClosureOperator.mk' M.closure M.closure_mono M.le_closure fun A ↦ (M.closure_idem A).le

@[simp] theorem closureOperator_apply (M : QPolymatroid F E) (A : Submodule F E) :
    M.closureOperator A = M.closure A := by rfl

/-- Cyclic subspace in a $q$-polymatroid. -/
def IsCyclic (M : QPolymatroid F E) (X : Submodule F E) : Prop :=
  ∀ H ≤ X, Module.finrank F H + 1 = Module.finrank F X →
    M.rk X = M.rk H ∨ (0 < M.rk X - M.rk H ∧
      ∃ a : Submodule F E, Module.finrank F a = 1 ∧ a ≤ X ∧ ¬ a ≤ H ∧ M.rk X - M.rk H < M.rk a)

theorem isCyclic_def (M : QPolymatroid F E) (X : Submodule F E) :
    M.IsCyclic X ↔ ∀ H ≤ X, Module.finrank F H + 1 = Module.finrank F X →
      M.rk X = M.rk H ∨ (0 < M.rk X - M.rk H ∧
        ∃ a : Submodule F E,
          Module.finrank F a = 1 ∧ a ≤ X ∧ ¬ a ≤ H ∧ M.rk X - M.rk H < M.rk a) := Iff.rfl

@[simp] theorem isCyclic_bot (M : QPolymatroid F E) : M.IsCyclic ⊥ := by
  intro H _ hdim; rw [finrank_bot] at hdim; omega

/-- A subspace `X` is a cyclic flat of `M` if it is both a flat and cyclic in `M`. -/
def IsCyclicFlat (M : QPolymatroid F E) (X : Submodule F E) : Prop := M.IsFlat X ∧ M.IsCyclic X

theorem isCyclicFlat_def (M : QPolymatroid F E) (X : Submodule F E) :
    M.IsCyclicFlat X ↔ M.IsFlat X ∧ M.IsCyclic X := Iff.rfl

/-- A $q$-polymatroid `M` is full if `⊥` is a flat and `⊤` is cyclic. -/
def IsFull (M : QPolymatroid F E) : Prop := M.IsFlat ⊥ ∧ M.IsCyclic ⊤

theorem isFull_def (M : QPolymatroid F E) : M.IsFull ↔ M.IsFlat ⊥ ∧ M.IsCyclic ⊤ := Iff.rfl
end CoreTheory

/-! ### 5. Linear and Lattice Equivalences -/

section Equivalences
variable {F E E₁ E₂ E₃ : Type*} [DivisionRing F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
  [AddCommGroup E₃] [Module F E₃] [FiniteDimensional F E₃]

/-- Bundled `F`-linear equivalence between two $q$-polymatroids `M₁` and `M₂`. -/
@[ext]
structure Equiv (M₁ : QPolymatroid F E₁) (M₂ : QPolymatroid F E₂) where
  /-- The underlying `F`-linear equivalence `E₁ ≃ₗ[F] E₂`. -/
  toLinearEquiv : E₁ ≃ₗ[F] E₂
  /-- Preservation of subspace rank along `Submodule.map toLinearEquiv`. -/
  map_rk' : ∀ V : Submodule F E₁, M₂.rk (V.map toLinearEquiv.toLinearMap) = M₁.rk V

namespace Equiv
omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma map_map_symm (e : E₁ ≃ₗ[F] E₂) (W : Submodule F E₂) :
    (W.map e.symm.toLinearMap).map e.toLinearMap = W := by rw [← Submodule.map_comp]; ext x; simp

@[simp] theorem map_rk {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂}
    (e : M₁.Equiv M₂) (V : Submodule F E₁) :
    M₂.rk (V.map e.toLinearEquiv.toLinearMap) = M₁.rk V := e.map_rk' V

/-- Reflexive $q$-polymatroid equivalence on `M`. -/
def refl (M : QPolymatroid F E) : M.Equiv M := ⟨LinearEquiv.refl F E, fun V ↦ by simp⟩

/-- Symmetric $q$-polymatroid equivalence. -/
def symm {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂} (e : M₁.Equiv M₂) : M₂.Equiv M₁ :=
  ⟨e.toLinearEquiv.symm, fun W ↦ by
    have h := e.map_rk (W.map e.toLinearEquiv.symm.toLinearMap)
    rw [map_map_symm] at h; exact h.symm⟩

/-- Transitive composition of $q$-polymatroid equivalences. -/
def trans {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂} {M₃ : QPolymatroid F E₃}
    (e₁ : M₁.Equiv M₂) (e₂ : M₂.Equiv M₃) : M₁.Equiv M₃ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun V ↦ by
    change M₃.rk (V.map (e₂.toLinearEquiv.toLinearMap.comp e₁.toLinearEquiv.toLinearMap)) = _
    rw [Submodule.map_comp, e₂.map_rk, e₁.map_rk]⟩
end Equiv

/-- Lattice equivalence between two $q$-polymatroids (`Submodule F E₁ ≃o Submodule F E₂`). -/
@[ext]
structure LatticeEquiv (M₁ : QPolymatroid F E₁) (M₂ : QPolymatroid F E₂) where
  /-- The underlying order isomorphism `Submodule F E₁ ≃o Submodule F E₂`. -/
  toOrderIso : Submodule F E₁ ≃o Submodule F E₂
  /-- Preservation of subspace rank along `toOrderIso`. -/
  map_rk' : ∀ V : Submodule F E₁, M₂.rk (toOrderIso V) = M₁.rk V

namespace LatticeEquiv
@[simp] theorem map_rk {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂}
    (φ : M₁.LatticeEquiv M₂) (V : Submodule F E₁) :
    M₂.rk (φ.toOrderIso V) = M₁.rk V := φ.map_rk' V

/-- Reflexive lattice equivalence on `M`. -/
def refl (M : QPolymatroid F E) : M.LatticeEquiv M := ⟨OrderIso.refl _, fun _ ↦ rfl⟩

/-- Symmetric lattice equivalence. -/
def symm {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂} (φ : M₁.LatticeEquiv M₂) :
    M₂.LatticeEquiv M₁ :=
  ⟨φ.toOrderIso.symm, fun W ↦ by have h := φ.map_rk (φ.toOrderIso.symm W); simpa using h.symm⟩

/-- Transitive composition of lattice equivalences. -/
def trans {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂} {M₃ : QPolymatroid F E₃}
    (φ₁ : M₁.LatticeEquiv M₂) (φ₂ : M₂.LatticeEquiv M₃) : M₁.LatticeEquiv M₃ :=
  ⟨φ₁.toOrderIso.trans φ₂.toOrderIso, fun V ↦ by simp [φ₂.map_rk, φ₁.map_rk]⟩
end LatticeEquiv

/-- Every linear equivalence `M₁.Equiv M₂` induces a lattice equivalence `M₁.LatticeEquiv M₂`. -/
def Equiv.toLatticeEquiv {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂} (e : M₁.Equiv M₂) :
    M₁.LatticeEquiv M₂ where
  toOrderIso :=
    { toFun := fun V ↦ V.map e.toLinearEquiv.toLinearMap
      invFun := fun W ↦ W.map e.toLinearEquiv.symm.toLinearMap
      left_inv := Equiv.map_map_symm e.toLinearEquiv.symm
      right_inv := Equiv.map_map_symm e.toLinearEquiv
      map_rel_iff' := fun {V₁ V₂} ↦
        Submodule.map_le_map_iff_of_injective e.toLinearEquiv.injective V₁ V₂ }
  map_rk' V := e.map_rk V
end Equivalences
end QPolymatroid
end Combinatorics

/-! ### 6. Canonical Q-Matroid Embedding, Integrality Converse, and Binary Witnesses -/

namespace QMatroid
section ToQPolymatroid
variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Canonical embedding of `QMatroid F E` into `Combinatorics.QPolymatroid F E`. -/
noncomputable def toQPolymatroid (M : QMatroid F E) : Combinatorics.QPolymatroid F E where
  rk V := M.rk V
  rk_nonneg V := Nat.cast_nonneg (M.rk V)
  rk_le_finrank V := Nat.cast_le.mpr (M.rk_le_finrank V)
  rk_mono _ _ hVW := Nat.cast_le.mpr (M.rk_mono hVW)
  rk_submodular V W := by
    have h := M.rk_submodular V W
    exact_mod_cast (by omega : M.rk (V ⊓ W) + M.rk (V ⊔ W) ≤ M.rk V + M.rk W)

@[simp] theorem toQPolymatroid_rk (M : QMatroid F E) (V : Submodule F E) :
    M.toQPolymatroid.rk V = (M.rk V : ℝ) := by rfl

@[simp] theorem toQPolymatroid_rank (M : QMatroid F E) :
    M.toQPolymatroid.rank = (M.rank : ℝ) := by rfl

theorem toQPolymatroid_injective : Function.Injective (toQPolymatroid (F := F) (E := E)) :=
  fun _ _ h ↦ ext_rk fun V ↦ by simpa using congrArg (fun P ↦ P.rk V) h

theorem toQPolymatroid_isDenominator_one (M : QMatroid F E) :
    M.toQPolymatroid.IsDenominator 1 := ⟨one_pos, fun X ↦ ⟨M.rk X, by simp⟩⟩

@[simp] theorem toQPolymatroid_isStrongIndep_iff (M : QMatroid F E) (I : Submodule F E) :
    M.toQPolymatroid.IsStrongIndep I ↔ M.IsIndep I := by
  rw [Combinatorics.QPolymatroid.isStrongIndep_def, isIndep_def, toQPolymatroid_rk, Nat.cast_inj]

@[simp] theorem toQPolymatroid_isMuIndep_one_iff (M : QMatroid F E) (I : Submodule F E) :
    M.toQPolymatroid.IsMuIndep 1 I ↔ M.IsIndep I := by
  rw [Combinatorics.QPolymatroid.isMuIndep_one_iff, toQPolymatroid_isStrongIndep_iff]

@[simp] theorem toQPolymatroid_isFlat_iff (M : QMatroid F E) (X : Submodule F E) :
    M.toQPolymatroid.IsFlat X ↔ M.IsFlat X := by
  simp only [Combinatorics.QPolymatroid.isFlat_iff_forall_notMem, isFlat_def, toQPolymatroid_rk,
    Nat.cast_lt]

@[simp] theorem toQPolymatroid_closure (M : QMatroid F E) (X : Submodule F E) :
    M.toQPolymatroid.closure X = M.closure X := by
  ext a; simp only [Combinatorics.QPolymatroid.mem_closure_iff, mem_closure_iff, toQPolymatroid_rk,
    Nat.cast_inj]

@[simp] theorem toQPolymatroid_isCyclic_iff (M : QMatroid F E) (X : Submodule F E) :
    M.toQPolymatroid.IsCyclic X ↔ M.IsCyclic X := by
  rw [Combinatorics.QPolymatroid.isCyclic_def, isCyclic_iff_forall_codim_one]
  refine forall₂_congr fun H _ ↦ imp_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with heq | ⟨hpos, a, ha1, _, _, hlt⟩
    · rw [toQPolymatroid_rk, toQPolymatroid_rk] at heq; exact (Nat.cast_inj.mp heq).symm
    · rw [toQPolymatroid_rk, toQPolymatroid_rk] at hpos hlt; rw [toQPolymatroid_rk] at hlt
      have hHltX : M.rk H + 1 ≤ M.rk X :=
        Nat.cast_lt (α := ℝ).mp (by linarith : (M.rk H : ℝ) < (M.rk X : ℝ))
      have hR : (M.rk H : ℝ) + 1 ≤ (M.rk X : ℝ) := by exact_mod_cast hHltX
      have haR : (M.rk a : ℝ) ≤ 1 := by exact_mod_cast (ha1 ▸ M.rk_le_finrank a : M.rk a ≤ 1)
      linarith
  · left; rw [toQPolymatroid_rk, toQPolymatroid_rk, h]

private lemma isOpen_iff_isCyclic_divRing (M : QMatroid F E) (V : Submodule F E) :
    M.IsOpen V ↔ M.IsCyclic V := by
  rw [isCyclic_iff_forall_codim_one]
  refine ⟨fun ⟨S, hS, hEq⟩ H hHV hdim ↦ ?_, fun hcodim ↦ ?_⟩
  · have hexC : ∃ C ∈ S, ¬ C ≤ H := by
      by_contra hall; push Not at hall
      have := Submodule.finrank_mono (hEq ▸ sSup_le hall : V ≤ H); omega
    obtain ⟨C, hCS, hCH⟩ := hexC; have hCV : C ≤ V := hEq ▸ le_sSup hCS; have hC := hS C hCS
    have hind := hC.2 (C ⊓ H) (lt_of_le_not_ge inf_le_left fun hle ↦ hCH (hle.trans inf_le_right))
    have hltH := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge le_sup_right fun hle ↦ hCH (le_sup_left.trans hle) : H < C ⊔ H)
    have hleV := Submodule.finrank_mono (sup_le hCV hHV)
    have hsupV : C ⊔ H = V := Submodule.eq_of_le_of_finrank_eq (sup_le hCV hHV) (by omega)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq C H; rw [hsupV] at hgrass
    have := (M.isDep_iff_rk_lt_finrank C).mp hC.1; have := hind.rk_eq_finrank
    have := M.rk_mono (inf_le_left : C ⊓ H ≤ C)
    have hsub := M.rk_submodular C H; rw [hsupV] at hsub; have := M.rk_mono hHV; omega
  · set O : Submodule F E := sSup {C | M.IsCircuit C ∧ C ≤ V}
    have hOV : O ≤ V := sSup_le fun _ h ↦ h.2
    rw [M.isOpen_iff_sSup_circuits]; by_contra hne
    obtain ⟨K, hKV, hinfOK, hsupOK⟩ := exists_isCompl_within_subspace hOV
    have hgrassOK := Submodule.finrank_sup_add_finrank_inf_eq O K
    rw [hsupOK, hinfOK, finrank_bot, add_zero] at hgrassOK
    have hltdim := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hOV (Ne.symm hne))
    obtain ⟨K', hK'K, hdimK'⟩ :=
      Submodule.exists_le_and_finrank_eq K (by omega : Module.finrank F K - 1 ≤ Module.finrank F K)
    let H : Submodule F E := O ⊔ K'; have hHV : H ≤ V := sup_le hOV (hK'K.trans hKV)
    have hinfOK' : O ⊓ K' = ⊥ := eq_bot_iff.mpr ((inf_le_inf_left O hK'K).trans hinfOK.le)
    have hgrassH := Submodule.finrank_sup_add_finrank_inf_eq O K'
    rw [hinfOK', finrank_bot, add_zero] at hgrassH
    have hrkHV : M.rk H = M.rk V := hcodim H hHV (by
      change Module.finrank F ↥(O ⊔ K') + 1 = _; omega)
    obtain ⟨B, hBH, hBind, hBrk⟩ := M.exists_isBasis H
    obtain ⟨x, hxV, hxH⟩ := not_le_iff_exists_mem_notMem.mp fun hVH : V ≤ H ↦ by
      have := Submodule.finrank_mono hVH; change _ ≤ Module.finrank F ↥(O ⊔ K') at this; omega
    set D : Submodule F E := B ⊔ F ∙ x
    have hDV : D ≤ V := sup_le (hBH.trans hHV) (span_le.mpr (Set.singleton_subset_iff.mpr hxV))
    have hdimD : Module.finrank F D = Module.finrank F B + 1 :=
      Submodule.finrank_sup_span_singleton fun hx ↦ hxH (hBH hx)
    have hdepD : M.IsDep D := (M.isDep_iff_rk_lt_finrank D).mpr (by
      have := hBind.rk_eq_finrank; have := M.rk_mono hDV; omega)
    obtain ⟨C, hCD, hC⟩ := hdepD.exists_isCircuit_le
    have hCH : C ≤ H := (le_sSup ⟨hC, hCD.trans hDV⟩ : C ≤ O).trans le_sup_left
    have hinfDH := Submodule.sup_span_singleton_inf_eq_of_notMem_sup
      (by rwa [sup_eq_right.mpr hBH] : x ∉ B ⊔ H)
    rw [inf_eq_left.mpr hBH] at hinfDH
    exact hC.1 (hBind.mono (hinfDH ▸ le_inf hCD hCH))

@[simp] theorem toQPolymatroid_isCyclicFlat_iff (M : QMatroid F E) (X : Submodule F E) :
    M.toQPolymatroid.IsCyclicFlat X ↔ M.IsCyclicFlat X := by
  rw [Combinatorics.QPolymatroid.isCyclicFlat_def, isCyclicFlat_def, toQPolymatroid_isFlat_iff,
    toQPolymatroid_isCyclic_iff, isOpen_iff_isCyclic_divRing]

theorem existsUnique_toQPolymatroid_eq {P : Combinatorics.QPolymatroid F E}
    (hP : ∀ X : Submodule F E, ∃ k : ℕ, P.rk X = k) :
    ∃! M : QMatroid F E, M.toQPolymatroid = P := by
  choose r hr using hP
  refine ⟨⟨r, fun V ↦ by exact_mod_cast hr V ▸ P.rk_le_finrank V,
    fun V W hVW ↦ by exact_mod_cast hr V ▸ hr W ▸ P.rk_mono hVW, fun V W ↦ ?_⟩,
    Combinatorics.QPolymatroid.ext_rk fun V ↦ (hr V).symm, fun _ hM' ↦
    toQPolymatroid_injective (hM'.trans (Combinatorics.QPolymatroid.ext_rk fun V ↦ hr V))⟩
  have h := P.rk_submodular V W; rw [hr (V ⊓ W), hr (V ⊔ W), hr V, hr W] at h
  have hnat : r (V ⊓ W) + r (V ⊔ W) ≤ r V + r W := by exact_mod_cast h
  omega

theorem existsUnique_of_isDenominator_one {P : Combinatorics.QPolymatroid F E}
    (hP : P.IsDenominator 1) : ∃! M : QMatroid F E, M.toQPolymatroid = P :=
  existsUnique_toQPolymatroid_eq (P.isDenominator_one_iff.mp hP)
end ToQPolymatroid

section Witnesses
/-- Fractional $q$-polymatroid `(1/2) U_{1,2} + (1/2) U_{2,2}` on `Fin 2 → ZMod 2`. -/
noncomputable def halfUniformFreeZMod2 :
    Combinatorics.QPolymatroid (ZMod 2) (Fin 2 → ZMod 2) :=
  ((uniform (ZMod 2) (Fin 2 → ZMod 2) 1).toQPolymatroid).convComb
    ((free (ZMod 2) (Fin 2 → ZMod 2)).toQPolymatroid) (1 / 2) (by norm_num) (by norm_num)

private lemma zmod2_e0_ne_zero : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 :=
  fun h ↦ by have h0 := congrFun h 0; simp at h0

private lemma zmod2_e1_ne_zero : (![0, 1] : Fin 2 → ZMod 2) ≠ 0 :=
  fun h ↦ by have h1 := congrFun h 1; simp at h1

private lemma zmod2_e1_notMem_span_e0 :
    (![0, 1] : Fin 2 → ZMod 2) ∉ (ZMod 2) ∙ (![1, 0] : Fin 2 → ZMod 2) := by
  intro h; rcases Submodule.mem_span_singleton.mp h with ⟨c, hc⟩
  have h1 := congrFun hc 1; simp at h1

private lemma halfUniformFreeZMod2_rk_of_finrank_one
    {V : Submodule (ZMod 2) (Fin 2 → ZMod 2)} (hV : Module.finrank (ZMod 2) V = 1) :
    halfUniformFreeZMod2.rk V = 1 := by
  simp only [halfUniformFreeZMod2, Combinatorics.QPolymatroid.convComb_rk_apply,
    toQPolymatroid_rk, uniform_rk_apply, free_def, hV, Module.finrank_fin_fun]; norm_num

theorem halfUniformFreeZMod2_rank : halfUniformFreeZMod2.rank = 3 / 2 := by
  simp only [halfUniformFreeZMod2, Combinatorics.QPolymatroid.convComb_rank, toQPolymatroid_rank,
    uniform_rank, free_def, Module.finrank_fin_fun]; norm_num

private lemma halfUniformFreeZMod2_cases (X : Submodule (ZMod 2) (Fin 2 → ZMod 2)) :
    (Module.finrank (ZMod 2) X = 0 ∧ halfUniformFreeZMod2.rk X = 0) ∨
      (Module.finrank (ZMod 2) X = 1 ∧ halfUniformFreeZMod2.rk X = 1) ∨
      (Module.finrank (ZMod 2) X = 2 ∧ halfUniformFreeZMod2.rk X = 3 / 2) := by
  have hle : Module.finrank (ZMod 2) X ≤ 2 := by
    have h := Submodule.finrank_le X; rwa [Module.finrank_fin_fun] at h
  interval_cases hdim : Module.finrank (ZMod 2) X
  · left; exact ⟨rfl, by rw [finrank_eq_zero.mp hdim, Combinatorics.QPolymatroid.rk_bot]⟩
  · right; left; exact ⟨rfl, halfUniformFreeZMod2_rk_of_finrank_one hdim⟩
  · right; right
    have htop : X = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hdim, Module.finrank_fin_fun])
    exact ⟨rfl, by rw [htop, Combinatorics.QPolymatroid.rk_top, halfUniformFreeZMod2_rank]⟩

theorem halfUniformFreeZMod2_not_isDenominator_one :
    ¬ halfUniformFreeZMod2.IsDenominator 1 := by
  rw [Combinatorics.QPolymatroid.isDenominator_one_iff]; rintro h; obtain ⟨k, hk⟩ := h ⊤
  rw [Combinatorics.QPolymatroid.rk_top, halfUniformFreeZMod2_rank] at hk
  have hnat : 2 * k = 3 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 3)
  omega

theorem not_exists_toQPolymatroid_eq_halfUniformFreeZMod2 :
    ¬ ∃ M : QMatroid (ZMod 2) (Fin 2 → ZMod 2), M.toQPolymatroid = halfUniformFreeZMod2 :=
  fun ⟨M, hM⟩ ↦ halfUniformFreeZMod2_not_isDenominator_one (hM ▸ M.toQPolymatroid_isDenominator_one)

theorem halfUniformFreeZMod2_isPrincipalDenominator_two :
    halfUniformFreeZMod2.IsPrincipalDenominator 2 := by
  refine ⟨⟨by norm_num, fun X ↦ ?_⟩, fun μ hμ ↦ ?_⟩
  · rcases halfUniformFreeZMod2_cases X with ⟨_, hr⟩ | ⟨_, hr⟩ | ⟨_, hr⟩ <;> rw [hr]
    · exact ⟨0, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨3, by norm_num⟩
  · let L₀ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := (ZMod 2) ∙ (![1, 0] : Fin 2 → ZMod 2)
    have h0 : Module.finrank (ZMod 2) L₀ = 1 := finrank_span_singleton zmod2_e0_ne_zero
    have hi : halfUniformFreeZMod2.IsStrongIndep L₀ := by
      rw [Combinatorics.QPolymatroid.isStrongIndep_def, halfUniformFreeZMod2_rk_of_finrank_one h0,
        h0, Nat.cast_one]
    obtain ⟨m, _, rfl⟩ := hμ.exists_nat_of_exists_isStrongIndep ⟨L₀, h0, hi⟩
    have hmne1 : m ≠ 1 := fun h1 ↦
      halfUniformFreeZMod2_not_isDenominator_one (by subst h1; simpa using hμ)
    exact_mod_cast (by omega : 2 ≤ m)

theorem halfUniformFreeZMod2_isFull : halfUniformFreeZMod2.IsFull := by
  refine ⟨fun v hv1 _ ↦ ?_, fun H _ hdim ↦ ?_⟩
  · rw [bot_sup_eq, Combinatorics.QPolymatroid.rk_bot,
      halfUniformFreeZMod2_rk_of_finrank_one hv1]; norm_num
  · rw [finrank_top, Module.finrank_fin_fun] at hdim
    have hH1 : Module.finrank (ZMod 2) H = 1 := by omega
    right; rw [Combinatorics.QPolymatroid.rk_top, halfUniformFreeZMod2_rank,
      halfUniformFreeZMod2_rk_of_finrank_one hH1]
    refine ⟨by norm_num, ?_⟩
    let L₀ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := (ZMod 2) ∙ (![1, 0] : Fin 2 → ZMod 2)
    let L₁ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := (ZMod 2) ∙ (![0, 1] : Fin 2 → ZMod 2)
    have h0 : Module.finrank (ZMod 2) L₀ = 1 := finrank_span_singleton zmod2_e0_ne_zero
    have h1 : Module.finrank (ZMod 2) L₁ = 1 := finrank_span_singleton zmod2_e1_ne_zero
    by_cases hle0 : L₀ ≤ H
    · refine ⟨L₁, h1, le_top, fun hle1 ↦ ?_,
        by rw [halfUniformFreeZMod2_rk_of_finrank_one h1]; norm_num⟩
      have hle := Submodule.finrank_mono (sup_le hle0 hle1)
      rw [Submodule.finrank_sup_span_singleton zmod2_e1_notMem_span_e0, h0] at hle; omega
    · exact ⟨L₀, h0, le_top, hle0, by rw [halfUniformFreeZMod2_rk_of_finrank_one h0]; norm_num⟩

theorem halfUniformFreeZMod2_isMuCircuit_one_top :
    halfUniformFreeZMod2.IsMuCircuit 1 ⊤ := by
  refine ⟨fun h ↦ ?_, fun J hJ ↦ ?_⟩
  · have htop := (halfUniformFreeZMod2.isMuIndep_one_iff ⊤).mp h
    rw [Combinatorics.QPolymatroid.isStrongIndep_def, Combinatorics.QPolymatroid.rk_top,
      halfUniformFreeZMod2_rank, finrank_top, Module.finrank_fin_fun] at htop; norm_num at htop
  · rw [Combinatorics.QPolymatroid.isMuIndep_one_iff, Combinatorics.QPolymatroid.isStrongIndep_def]
    have hlt := Submodule.finrank_lt_finrank_of_lt hJ
    rw [finrank_top, Module.finrank_fin_fun] at hlt
    rcases halfUniformFreeZMod2_cases J with ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, _⟩
    · rw [hr, hd, Nat.cast_zero]
    · rw [hr, hd, Nat.cast_one]
    · omega

theorem halfUniformFreeZMod2_isMuIndep_two_top :
    halfUniformFreeZMod2.IsMuIndep 2 ⊤ := fun J _ ↦ by
  rcases halfUniformFreeZMod2_cases J with ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩ <;>
    (rw [hd, hr]; norm_num)
end Witnesses
end QMatroid
