module

public import PaperLib.Logic.ReverseMathematics.HenkinHierarchy
public import PaperLib.Logic.ReverseMathematics.WeakArithmeticPrinciples
public import PaperLib.Logic.ReverseMathematics.WeakSubsystemEquiv

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Computability.Inseparable
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn

/-!
# Weak König's Lemma and $\Sigma^0_1$-Separation in $\mathcal{L}_2^{\mathrm{exp}}$

This module formalizes Weak König's Lemma (`ModelsWKL0`) and $\Sigma^0_1$-separation
(`ModelsSigma1Sep`) over two-sorted structures $(M, \mathcal{S})$ in $\mathcal{L}_2^{\mathrm{exp}}$,
proves their equivalence over $\mathsf{RCA}_0$, and derives $\omega$-model characterizations and
separation witnesses:
- `ModelsACA0.modelsWKL0`: $\mathsf{ACA}_0$ implies `ModelsWKL0` via
  `ModelsACA0.exists_infinite_branch_of_finBranchTree`.
- `ModelsWKL0.modelsSigma1Sep`: `ModelsWKL0` implies `ModelsSigma1Sep` via the bounded separating
  tree.
- `ModelsSigma1Sep.modelsWKL0`: over `ModelsRCA0`, `ModelsSigma1Sep` implies `ModelsWKL0` via
  disjoint $\Sigma^0_1$ child-termination race formulas, `ModelsRCA0.exists_primRec_trace`, and
  $\Pi^0_1$-induction (`modelsWKL0_iff_modelsSigma1Sep`).
- `modelsWKL0_nat_iff_isInfPrefixClosedTreeM`, `modelsWKL0_nat_iff_henkin`, `modelsWKL0_nat_univ`,
  `not_modelsWKL0_nat_empty`, `not_modelsWKL0_computableOmegaModel` (via
  `TauCeti.exists_computablyInseparable_rePred`).

## Main declarations

- `ModelsWKL0`, `modelsWKL0_def`, `modelsWKL0_iff`: Weak König's Lemma in
  $\mathcal{L}_2^{\mathrm{exp}}$.
- `ModelsSigma1Sep`, `modelsSigma1Sep_def`, `modelsSigma1Sep_iff`: $\Sigma^0_1$-separation scheme.
- `ModelsACA0.modelsWKL0`, `ModelsWKL0.modelsSigma1Sep`, `ModelsSigma1Sep.modelsWKL0`,
  `modelsWKL0_iff_modelsSigma1Sep`: $\mathsf{ACA}_0$ implication and $\mathsf{RCA}_0$ equivalence.
- `isCodedFun_nat_iff_isCodedFunction`, `modelsWKL0_nat_iff_isInfPrefixClosedTreeM`,
  `modelsWKL0_nat_iff_henkin`, `modelsWKL0_nat_univ`, `not_modelsWKL0_nat_empty`,
  `modelsSigma1Sep_nat_univ`, `not_modelsSigma1Sep_nat_empty`,
  `not_modelsWKL0_computableOmegaModel`, `not_modelsSigma1Sep_computableOmegaModel`:
  $\omega$-model characterizations and separation witnesses.
-/

@[expose] public section

section Helpers
namespace ExpArith

variable {M : Type*} [ExpArith M]

private theorem mUnpair1_le' {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (p : M) :
    mUnpair1 p ≤ p := (le_mPair_left hI0 _ _).trans_eq (mPair_mUnpair hI0 p)

private theorem mUnpair2_le' {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (p : M) :
    mUnpair2 p ≤ p := (le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 p)

/-- Internal Cantor pairing at $(0, 0)$ equals $0$. -/
@[simp, grind =] theorem mPair_zero_zero : mPair (0 : M) 0 = 0 := by
  rw [mPair_def, add_zero]; exact (divM_eq_and_modM_eq (q := 0) (r := 0) (by simp) two_pos).1

/-- Any element strictly below $2$ in an `ExpArith` carrier is $0$ or $1$. -/
theorem eq_zero_or_one_of_lt_two {x : M} (hx : x < 2) : x = 0 ∨ x = 1 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ x) with h0 | hpos
  · exact Or.inl h0.symm
  · exact Or.inr (le_antisymm (lt_add_one_iff.mp (by rwa [one_add_one_eq_two]))
      (by simpa using add_one_le_iff.mpr hpos))

/-- Any pair `mPair n c` with `c < exp2 n` is a valid binary coded sequence `IsCodedSeqM 2 1`. -/
theorem isCodedSeqM_mPair_binary {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) {n c : M}
    (hc : c < exp2 n) : IsCodedSeqM (2 : M) 1 (mPair n c) := by
  rw [isCodedSeqM_iff, mUnpair1_mPair hI0, mUnpair2_mPair hI0, one_mul]
  exact ⟨hc, fun i _ ↦ by rw [← exp2_one (M := M)]; exact seqAt_lt hI0 1 c i⟩

/-- Truncating a node `p` to length `n ≤ mUnpair1 p` yields a valid prefix of `p`. -/
theorem isSeqPrefixM_mPair_seqPrefix {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) {n p : M}
    (hn : n ≤ mUnpair1 p) :
    IsCodedSeqM (2 : M) 1 (mPair n (seqPrefix 1 (mUnpair2 p) n)) ∧
      IsSeqPrefixM 1 (mPair n (seqPrefix 1 (mUnpair2 p) n)) p := by
  have hlt : seqPrefix 1 (mUnpair2 p) n < exp2 n := by
    simpa [one_mul] using seqPrefix_lt hI0 (1 : M) (mUnpair2 p) n
  refine ⟨isCodedSeqM_mPair_binary hI0 hlt, ?_⟩
  rw [isSeqPrefixM_iff, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  exact ⟨hn, fun i hi ↦ seqAt_seqPrefix hI0 hi⟩

end ExpArith

private def fv {n : ℕ} (i : ℕ) (h : i < n := by omega) : L2Term n := .var ⟨i, h⟩

private theorem eval_fv {M : Type*} [ExpArith M] {n : ℕ} (i : ℕ) (h : i < n) (v : Fin n → M) :
    (fv i h).eval v = v ⟨i, h⟩ := rfl

private theorem snoc_mk_lt {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {i : ℕ} {h : i < m + 1}
    (hi : i < m) : Fin.snoc (α := fun _ ↦ α) v x ⟨i, h⟩ = v ⟨i, hi⟩ := by
  have heq : (⟨i, h⟩ : Fin (m + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl; rw [heq, Fin.snoc_castSucc]

private theorem snoc_mk_last {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {h : m < m + 1} :
    Fin.snoc (α := fun _ ↦ α) v x ⟨m, h⟩ = x := by
  have heq : (⟨m, h⟩ : Fin (m + 1)) = Fin.last m := rfl; rw [heq, Fin.snoc_last]

private def mapLast₂ {m n : ℕ} (h : m ≤ n) (a b : Fin n) : Fin (m + 2) → Fin n
  | ⟨j, _⟩ => if hjm : j < m then ⟨j, Nat.lt_of_lt_of_le hjm h⟩ else if j = m then a else b

private def map₂ {n : ℕ} (a b : Fin n) : Fin 2 → Fin n | ⟨0, _⟩ => a | ⟨1, _⟩ => b

private theorem map₂_0 {n : ℕ} (a b : Fin n) {h : 0 < 2} : map₂ a b ⟨0, h⟩ = a := rfl

private theorem map₂_1 {n : ℕ} (a b : Fin n) {h : 1 < 2} : map₂ a b ⟨1, h⟩ = b := rfl

private def map₃ {n : ℕ} (a b c : Fin n) : Fin 3 → Fin n
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c

private theorem map₃_0 {n : ℕ} (a b c : Fin n) {h : 0 < 3} : map₃ a b c ⟨0, h⟩ = a := rfl

private theorem map₃_1 {n : ℕ} (a b c : Fin n) {h : 1 < 3} : map₃ a b c ⟨1, h⟩ = b := rfl

private theorem map₃_2 {n : ℕ} (a b c : Fin n) {h : 2 < 3} : map₃ a b c ⟨2, h⟩ = c := rfl

end Helpers

section SubsystemsWKL0AndSigma1Sep

/-- Weak König's Lemma subsystem $\mathsf{WKL}_0$ on $(M, \mathcal{S})$: $\mathsf{RCA}_0$ plus
existence of a coded infinite binary branch for every infinite prefix-closed coded $2$-ary tree
(`IsInfPrefixClosedTreeM M 𝒮 2 1 T`). -/
def ModelsWKL0 (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ModelsRCA0 M 𝒮 ∧ ∀ T : Set M, IsInfPrefixClosedTreeM M 𝒮 2 1 T →
    ∃ f : M → M, IsCodedFun M 𝒮 f ∧ (∀ x : M, f x < 2) ∧
      ∀ n : M, ∃ c < ExpArith.exp2 n,
        (∀ i < n, ExpArith.seqAt 1 c i = f i) ∧ ExpArith.mPair n c ∈ T

/-- Definitional unfolding of `ModelsWKL0`. -/
theorem modelsWKL0_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsWKL0 M 𝒮 = (ModelsRCA0 M 𝒮 ∧ ∀ T : Set M, IsInfPrefixClosedTreeM M 𝒮 2 1 T →
      ∃ f : M → M, IsCodedFun M 𝒮 f ∧ (∀ x : M, f x < 2) ∧
        ∀ n : M, ∃ c < ExpArith.exp2 n,
          (∀ i < n, ExpArith.seqAt 1 c i = f i) ∧ ExpArith.mPair n c ∈ T) := rfl

/-- $\Sigma^0_1$-separation scheme on $(M, \mathcal{S})$: any two disjoint $\Sigma^0_1$
predicates admit a separating set $C \in \mathcal{S}$. -/
def ModelsSigma1Sep (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ {m k : ℕ} (φ ψ : L2Formula (m + 1) k), φ.IsSigma 1 → ψ.IsSigma 1 →
    ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
      (∀ x : M, ¬ (φ.Holds (Fin.snoc v x) S ∧ ψ.Holds (Fin.snoc v x) S)) →
      ∃ C ∈ 𝒮, ∀ x : M,
        (φ.Holds (Fin.snoc v x) S → x ∈ C) ∧ (ψ.Holds (Fin.snoc v x) S → x ∉ C)

/-- Definitional unfolding of `ModelsSigma1Sep`. -/
theorem modelsSigma1Sep_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsSigma1Sep M 𝒮 =
      (∀ {m k : ℕ} (φ ψ : L2Formula (m + 1) k), φ.IsSigma 1 → ψ.IsSigma 1 →
        ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
          (∀ x : M, ¬ (φ.Holds (Fin.snoc v x) S ∧ ψ.Holds (Fin.snoc v x) S)) →
          ∃ C ∈ 𝒮, ∀ x : M,
            (φ.Holds (Fin.snoc v x) S → x ∈ C) ∧ (ψ.Holds (Fin.snoc v x) S → x ∉ C)) := rfl

variable {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}

/-- Equivalence characterization of `ModelsWKL0`. -/
@[simp, grind =] theorem modelsWKL0_iff :
    ModelsWKL0 M 𝒮 ↔ ModelsRCA0 M 𝒮 ∧ ∀ T : Set M, IsInfPrefixClosedTreeM M 𝒮 2 1 T →
      ∃ f : M → M, IsCodedFun M 𝒮 f ∧ (∀ x : M, f x < 2) ∧
        ∀ n : M, ∃ c < ExpArith.exp2 n,
          (∀ i < n, ExpArith.seqAt 1 c i = f i) ∧ ExpArith.mPair n c ∈ T := Iff.rfl

/-- Equivalence characterization of `ModelsSigma1Sep`. -/
@[simp, grind =] theorem modelsSigma1Sep_iff :
    ModelsSigma1Sep M 𝒮 ↔
      ∀ {m k : ℕ} (φ ψ : L2Formula (m + 1) k), φ.IsSigma 1 → ψ.IsSigma 1 →
        ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
          (∀ x : M, ¬ (φ.Holds (Fin.snoc v x) S ∧ ψ.Holds (Fin.snoc v x) S)) →
          ∃ C ∈ 𝒮, ∀ x : M,
            (φ.Holds (Fin.snoc v x) S → x ∈ C) ∧ (ψ.Holds (Fin.snoc v x) S → x ∉ C) := Iff.rfl

/-- Every model of $\mathsf{ACA}_0$ satisfies $\mathsf{WKL}_0$. -/
theorem ModelsACA0.modelsWKL0 (hACA : ModelsACA0 M 𝒮) : ModelsWKL0 M 𝒮 := by
  refine ⟨hACA.1, fun T hT ↦ ?_⟩
  simpa only [one_mul] using hACA.exists_infinite_branch_of_finBranchTree hT

end SubsystemsWKL0AndSigma1Sep

section WKL0ToSigma1Sep

private def sepTreeF {m k : ℕ} (θ₁ θ₂ : L2Formula (m + 2) k) : L2Formula (m + 1) k :=
  let ex₁ := L2Formula.bdExLt (fv (m + 1)) (θ₁.renameVars (mapLast₂ (by omega) ⟨m + 3, by omega⟩
    ⟨m + 4, by omega⟩))
  let ex₂ := L2Formula.bdExLt (fv (m + 1)) (θ₂.renameVars (mapLast₂ (by omega) ⟨m + 3, by omega⟩
    ⟨m + 4, by omega⟩))
  L2Formula.bdExLe (fv m) (L2Formula.bdExLe (fv m)
    ((ExpArith.mPairEqFormula (fv (m + 1)) (fv (m + 2)) (fv m)).and
      ((L2Formula.lt (fv (m + 2)) (.exp2 (.mul .one (fv (m + 1))))).and
        (L2Formula.bdAllLt (fv (m + 1))
          ((L2Formula.imp ex₁ (ExpArith.seqAtEqFormula .one (fv (m + 2)) (fv (m + 3)) .one)).and
            (L2Formula.imp ex₂
              (ExpArith.seqAtEqFormula .one (fv (m + 2)) (fv (m + 3)) .zero)))))))

private theorem isSigma0_sepTreeF {m k : ℕ} {θ₁ θ₂ : L2Formula (m + 2) k}
    (h₁ : θ₁.IsSigma0) (h₂ : θ₂.IsSigma0) : (sepTreeF θ₁ θ₂).IsSigma0 :=
  .bdExLe _ (.bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _) (.and (.lt _ _) (.bdAllLt _
    (.and (.imp (.bdExLt _ (h₁.renameVars _)) (ExpArith.isSigma0_seqAtEqFormula _ _ _ _))
      (.imp (.bdExLt _ (h₂.renameVars _)) (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)))))))

private theorem holds_sepTreeF_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ} (θ₁ θ₂ : L2Formula (m + 2) k)
    (v : Fin m → M) (S : Fin k → Set M) (p : M) :
    (sepTreeF θ₁ θ₂).Holds (Fin.snoc v p) S ↔
      IsCodedSeqM (2 : M) 1 p ∧ ∀ i < ExpArith.mUnpair1 p,
        ((∃ u < ExpArith.mUnpair1 p, θ₁.Holds (Fin.snoc (Fin.snoc v i) u) S) →
          ExpArith.seqAt 1 (ExpArith.mUnpair2 p) i = 1) ∧
        ((∃ u < ExpArith.mUnpair1 p, θ₂.Holds (Fin.snoc (Fin.snoc v i) u) S) →
          ExpArith.seqAt 1 (ExpArith.mUnpair2 p) i = 0) := by
  simp only [sepTreeF, L2Formula.holds_bdExLe, L2Formula.holds_and,
    ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_lt, L2Formula.holds_bdAllLt,
    L2Formula.holds_bdExLt, ExpArith.holds_seqAtEqFormula_iff hI0, L2Formula.holds_imp,
    L2Formula.holds_renameVars, L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_one,
    L2Term.eval_zero, eval_fv]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  have hv₁ (n c i u : M) : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v p) n) c) i) u ∘
      mapLast₂ (by omega) ⟨m + 3, by omega⟩ ⟨m + 4, by omega⟩) = Fin.snoc (Fin.snoc v i) u := by
    ext ⟨j, hj⟩; simp only [Function.comp_def, mapLast₂]; split_ifs with h1 h2
    · simp (discharger := omega) only [snoc_mk_lt]
    · subst h2; simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    · obtain rfl : j = m + 1 := by omega
      rw [snoc_mk_last, snoc_mk_last]
  simp only [hv₁, isCodedSeqM_iff]
  constructor
  · rintro ⟨n, _, c, _, hmp, hc, hall⟩
    rw [← hmp, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
    exact ⟨⟨hc, fun i _ ↦ by rw [← ExpArith.exp2_one (M := M)]; exact ExpArith.seqAt_lt hI0 1 c i⟩,
      hall⟩
  · rintro ⟨⟨hc, _⟩, hsep⟩
    exact ⟨ExpArith.mUnpair1 p, ExpArith.mUnpair1_le' hI0 p,
      ExpArith.mUnpair2 p, ExpArith.mUnpair2_le' hI0 p, ExpArith.mPair_mUnpair hI0 p, hc, hsep⟩

private theorem sepTree_inf {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ} (θ₁ θ₂ : L2Formula (m + 2) k)
    (h₁ : θ₁.IsSigma0) (h₂ : θ₂.IsSigma0) (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮)
    (hdisj : ∀ x : M, ¬ ((∃ u : M, θ₁.Holds (Fin.snoc (Fin.snoc v x) u) S) ∧
      (∃ u : M, θ₂.Holds (Fin.snoc (Fin.snoc v x) u) S)))
    (T : Set M) (hT_iff : ∀ p : M, p ∈ T ↔ (sepTreeF θ₁ θ₂).Holds (Fin.snoc v p) S) :
    ∀ n : M, ∃ p ∈ T, n ≤ ExpArith.mUnpair1 p := by
  let ex₁ : L2Formula (m + 3) k := L2Formula.bdExLt (fv m)
    (θ₁.renameVars (mapLast₂ (by omega) ⟨m + 1, by omega⟩ ⟨m + 3, by omega⟩))
  let ex₂ : L2Formula (m + 3) k := L2Formula.bdExLt (fv m)
    (θ₂.renameVars (mapLast₂ (by omega) ⟨m + 1, by omega⟩ ⟨m + 3, by omega⟩))
  let relF : L2Formula (m + 3) k :=
    (L2Formula.imp ex₁ (.eq (fv (m + 2)) .one)).and (L2Formula.imp ex₂ (.eq (fv (m + 2)) .zero))
  have hrelF : relF.IsSigma0 :=
    .and (.imp (.bdExLt _ (h₁.renameVars _)) (.eq _ _))
      (.imp (.bdExLt _ (h₂.renameVars _)) (.eq _ _))
  intro n
  have hrel_ev (i val : M) : relF.Holds (Fin.snoc (Fin.snoc (Fin.snoc v n) i) val) S ↔
      ((∃ u < n, θ₁.Holds (Fin.snoc (Fin.snoc v i) u) S) → val = 1) ∧
      ((∃ u < n, θ₂.Holds (Fin.snoc (Fin.snoc v i) u) S) → val = 0) := by
    simp only [relF, ex₁, ex₂, L2Formula.holds_and, L2Formula.holds_imp, L2Formula.holds_bdExLt,
      L2Formula.holds_eq, L2Formula.holds_renameVars, L2Term.eval_one, L2Term.eval_zero, eval_fv]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    have hv' (u : M) : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v n) i) val) u ∘
        mapLast₂ (by omega) ⟨m + 1, by omega⟩ ⟨m + 3, by omega⟩) = Fin.snoc (Fin.snoc v i) u := by
      ext ⟨j, hj⟩; simp only [Function.comp_def, mapLast₂]; split_ifs with h1 h2
      · simp (discharger := omega) only [snoc_mk_lt]
      · subst h2; simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
      · obtain rfl : j = m + 1 := by omega
        rw [snoc_mk_last, snoc_mk_last]
    simp only [hv']
  obtain ⟨c, hc, hsat⟩ := ExpArith.exists_seq_code_of_isigma0 hI0 relF hrelF
    (Fin.snoc v n) S hS (1 : M) n fun i _ ↦ by
      classical
      by_cases h1 : ∃ u < n, θ₁.Holds (Fin.snoc (Fin.snoc v i) u) S
      · refine ⟨1, by rw [ExpArith.exp2_one, ← one_add_one_eq_two]; exact ExpArith.lt_add_one 1,
          (hrel_ev i 1).mpr ⟨fun _ ↦ rfl, fun h2 ↦ False.elim (hdisj i
            ⟨let ⟨u, _, hu⟩ := h1; ⟨u, hu⟩, let ⟨u, _, hu⟩ := h2; ⟨u, hu⟩⟩)⟩⟩
      · exact ⟨0, ExpArith.exp2_pos 1, (hrel_ev i 0).mpr ⟨fun h1' ↦ absurd h1' h1, fun _ ↦ rfl⟩⟩
  refine ⟨ExpArith.mPair n c, (hT_iff _).mpr ((holds_sepTreeF_iff hI0 θ₁ θ₂ v S _).mpr ?_),
    by rw [ExpArith.mUnpair1_mPair hI0]⟩
  rw [one_mul] at hc
  refine ⟨ExpArith.isCodedSeqM_mPair_binary hI0 hc, fun i hi ↦ ?_⟩
  rw [ExpArith.mUnpair1_mPair hI0] at hi
  rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
  exact (hrel_ev i _).mp (hsat i hi)

/-- Weak König's Lemma implies $\Sigma^0_1$-separation (`ModelsWKL0 M 𝒮 → ModelsSigma1Sep M 𝒮`). -/
theorem ModelsWKL0.modelsSigma1Sep {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hWKL : ModelsWKL0 M 𝒮) : ModelsSigma1Sep M 𝒮 := by
  intro m k φ ψ hφ hψ v S hS hdisj
  have hI0 : ModelsISigma 0 M 𝒮 := hWKL.1.1.1
  obtain ⟨θ₁, hθ₁, hiff₁⟩ := exists_single_ex_of_isSigma1 hI0 hφ
  obtain ⟨θ₂, hθ₂, hiff₂⟩ := exists_single_ex_of_isSigma1 hI0 hψ
  let T : Set M := {p : M | (sepTreeF θ₁ θ₂).Holds (Fin.snoc v p) S}
  have hT_mem : T ∈ 𝒮 :=
    ModelsDelta1CA.mem_of_isSigma0 hWKL.1.1.2 (sepTreeF θ₁ θ₂) (isSigma0_sepTreeF hθ₁ hθ₂) v S hS
  have hT_iff : ∀ p : M, p ∈ T ↔ (sepTreeF θ₁ θ₂).Holds (Fin.snoc v p) S := fun _ ↦ Iff.rfl
  have hT : IsInfPrefixClosedTreeM M 𝒮 2 1 T := by
    refine ⟨hT_mem, fun p hp ↦ ((holds_sepTreeF_iff hI0 θ₁ θ₂ v S p).mp hp).1, ?_, ?_⟩
    · intro p₁ p₂ hp₁ hp₂ hpref
      rw [hT_iff, holds_sepTreeF_iff hI0]
      obtain ⟨_, hsep₂⟩ := (holds_sepTreeF_iff hI0 θ₁ θ₂ v S p₂).mp hp₂
      rw [isSeqPrefixM_iff] at hpref
      refine ⟨hp₁, fun i hi ↦ ?_⟩
      have hi₂ : i < ExpArith.mUnpair1 p₂ := lt_of_lt_of_le hi hpref.1
      rw [hpref.2 i hi]
      exact ⟨fun ⟨u, hu, hθ⟩ ↦ (hsep₂ i hi₂).1 ⟨u, lt_of_lt_of_le hu hpref.1, hθ⟩,
        fun ⟨u, hu, hθ⟩ ↦ (hsep₂ i hi₂).2 ⟨u, lt_of_lt_of_le hu hpref.1, hθ⟩⟩
    · exact sepTree_inf hI0 θ₁ θ₂ hθ₁ hθ₂ v S hS (fun x ⟨h1, h2⟩ ↦
        hdisj x ⟨(hiff₁ (Fin.snoc v x) S).mpr h1, (hiff₂ (Fin.snoc v x) S).mpr h2⟩) T hT_iff
  obtain ⟨f, hf_coded, _, hbranch⟩ := hWKL.2 T hT
  let G : Set M := {p : M | ∃ x : M, p = ExpArith.mPair x (f x)}
  let C : Set M := {x : M | f x = 1}
  have hC_mem : C ∈ 𝒮 := by
    let memC : L2Formula 1 1 := ExpArith.mPairMemFormula 0 (fv 0) .one
    have hset : C = {x : M | memC.Holds (Fin.snoc Fin.elim0 x) (fun _ ↦ G)} := by
      ext x; simp only [C, memC, Set.mem_ofPred_eq, ExpArith.holds_mPairMemFormula_iff hI0,
        eval_fv, L2Term.eval_one, G]
      simp (discharger := omega) only [snoc_mk_last]
      exact ⟨fun hx ↦ ⟨x, by rw [hx]⟩, fun ⟨x', hx'⟩ ↦ by
        obtain ⟨rfl, hfx'⟩ := ExpArith.mPair_injective hI0 hx'; exact hfx'.symm⟩
    rw [hset]
    exact ModelsDelta1CA.mem_of_isSigma0 hWKL.1.1.2 memC (ExpArith.isSigma0_mPairMemFormula _ _ _)
      Fin.elim0 (fun _ ↦ G) (fun _ ↦ hf_coded)
  refine ⟨C, hC_mem, fun x ↦ ⟨fun hφx ↦ ?_, fun hψx hfx ↦ ?_⟩⟩
  · obtain ⟨u, hu⟩ := (hiff₁ (Fin.snoc v x) S).mp hφx
    obtain ⟨c, _, hcf, hmc⟩ := hbranch (x + u + 1)
    have hsep := ((holds_sepTreeF_iff hI0 θ₁ θ₂ v S _).mp hmc).2
    rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hsep
    have hxlt : x < x + u + 1 := lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _)
    change f x = 1
    rw [← hcf x hxlt, (hsep x hxlt).1 ⟨u, lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _), hu⟩]
  · obtain ⟨u, hu⟩ := (hiff₂ (Fin.snoc v x) S).mp hψx
    obtain ⟨c, _, hcf, hmc⟩ := hbranch (x + u + 1)
    have hsep := ((holds_sepTreeF_iff hI0 θ₁ θ₂ v S _).mp hmc).2
    rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hsep
    have hxlt : x < x + u + 1 := lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _)
    have hfx1 : f x = 1 := hfx
    rw [← hcf x hxlt, (hsep x hxlt).2 ⟨u, lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _), hu⟩]
      at hfx1
    exact zero_ne_one hfx1

end WKL0ToSigma1Sep

section Sigma1SepToWKL0

private def childFailsF (b : L2Term 0) : L2Formula 2 1 :=
  L2Formula.bdExLe (fv 0) (L2Formula.bdExLe (fv 0)
    ((ExpArith.mPairEqFormula (fv 2) (fv 3) (fv 0)).and
      ((L2Formula.lt (fv 3) (.exp2 (.mul .one (fv 2)))).and
        (L2Formula.not (L2Formula.bdExLt (.exp2 (.add (.add (fv 2) .one) (fv 1)))
          ((ExpArith.mPairMemFormula 0 (.add (.add (fv 2) .one) (fv 1)) (fv 4)).and
            ((L2Formula.bdAllLt (fv 2) (L2Formula.bdExLt (.exp2 .one)
                ((ExpArith.seqAtEqFormula .one (fv 3) (fv 5) (fv 6)).and
                  (ExpArith.seqAtEqFormula .one (fv 4) (fv 5) (fv 6))))).and
              (ExpArith.seqAtEqFormula .one (fv 4) (fv 2) (b.rename Fin.elim0)))))))))

private theorem isSigma0_childFailsF (b : L2Term 0) : (childFailsF b).IsSigma0 :=
  .bdExLe _ (.bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _) (.and (.lt _ _)
    (.not (.bdExLt _ (.and (ExpArith.isSigma0_mPairMemFormula _ _ _) (.and (.bdAllLt _ (.bdExLt _
      (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _) (ExpArith.isSigma0_seqAtEqFormula _ _ _ _))))
      (ExpArith.isSigma0_seqAtEqFormula _ _ _ _))))))))

private theorem holds_childFailsF_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (b : L2Term 0) (hb : b.eval (M := M) Fin.elim0 < 2)
    (T : Set M) (s h : M) :
    (childFailsF b).Holds (Fin.snoc (Fin.snoc Fin.elim0 s) h) ![T] ↔
      IsCodedSeqM (2 : M) 1 s ∧ ∀ u < ExpArith.exp2 (ExpArith.mUnpair1 s + 1 + h),
        ExpArith.mPair (ExpArith.mUnpair1 s + 1 + h) u ∈ T → ¬ IsSeqPrefixM 1
          (ExpArith.mPair (ExpArith.mUnpair1 s + 1)
            (ExpArith.mUnpair2 s + ExpArith.exp2 (ExpArith.mUnpair1 s) * (b.eval Fin.elim0)))
          (ExpArith.mPair (ExpArith.mUnpair1 s + 1 + h) u) := by
  simp only [childFailsF, L2Formula.holds_bdExLe, L2Formula.holds_and,
    ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_lt, L2Formula.holds_not,
    L2Formula.holds_bdExLt, ExpArith.holds_mPairMemFormula_iff hI0, L2Formula.holds_bdAllLt,
    ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_add,
    L2Term.eval_one, L2Term.eval_rename, eval_fv, ExpArith.exp2_one]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  have hb' (w : Fin 0 → M) : b.eval w = b.eval Fin.elim0 := L2Term.eval_congr b fun j ↦ Fin.elim0 j
  simp only [hb', not_exists, not_and]
  have hpref_iff (hs : ExpArith.mUnpair2 s < ExpArith.exp2 (1 * ExpArith.mUnpair1 s)) (u : M) :
      IsSeqPrefixM 1 (ExpArith.mPair (ExpArith.mUnpair1 s + 1)
          (ExpArith.mUnpair2 s + ExpArith.exp2 (ExpArith.mUnpair1 s) * b.eval Fin.elim0))
        (ExpArith.mPair (ExpArith.mUnpair1 s + 1 + h) u) ↔
      ((∀ i < ExpArith.mUnpair1 s,
        ExpArith.seqAt 1 (ExpArith.mUnpair2 s) i = ExpArith.seqAt 1 u i) ∧
        ExpArith.seqAt 1 u (ExpArith.mUnpair1 s) = b.eval Fin.elim0) := by
    have happ := ExpArith.seqAt_append hI0 hs (by simpa [ExpArith.exp2_one] using hb)
    rw [one_mul] at happ
    rw [isSeqPrefixM_iff, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair1_mPair hI0,
      ExpArith.mUnpair2_mPair hI0, ExpArith.mUnpair2_mPair hI0]
    refine ⟨fun ⟨_, hall⟩ ↦ ⟨fun i hi ↦ ?_, ?_⟩, fun ⟨hall, hlast⟩ ↦ ⟨le_self_add, fun i hi ↦ ?_⟩⟩
    · rw [← happ.2.2 i hi]; exact hall i (lt_trans hi (ExpArith.lt_add_one _))
    · rw [← happ.2.1]; exact (hall _ (ExpArith.lt_add_one _)).symm
    · rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hlt | rfl
      · rw [happ.2.2 i hlt]; exact hall i hlt
      · rw [happ.2.1, hlast]
  constructor
  · rintro ⟨ℓ, _, c, _, hmp, hc, hno⟩
    have hℓ : ℓ = ExpArith.mUnpair1 s := by rw [← hmp, ExpArith.mUnpair1_mPair hI0]
    have hc' : c = ExpArith.mUnpair2 s := by rw [← hmp, ExpArith.mUnpair2_mPair hI0]
    subst hℓ hc'
    refine ⟨isCodedSeqM_iff.mpr ⟨hc, fun i _ ↦ by
        rw [← ExpArith.exp2_one (M := M)]; exact ExpArith.seqAt_lt hI0 _ _ _⟩,
      fun u hu hmem hpref ↦ ?_⟩
    obtain ⟨hall, hlast⟩ := (hpref_iff hc u).mp hpref
    exact hno u hu hmem (fun i hi ↦ ⟨ExpArith.seqAt 1 (ExpArith.mUnpair2 s) i,
      by rw [← ExpArith.exp2_one (M := M)]; exact ExpArith.seqAt_lt hI0 _ _ _, rfl,
      (hall i hi).symm⟩) hlast
  · rintro ⟨hs, hno⟩
    have hc := (isCodedSeqM_iff.mp hs).1
    refine ⟨ExpArith.mUnpair1 s, ExpArith.mUnpair1_le' hI0 s,
      ExpArith.mUnpair2 s, ExpArith.mUnpair2_le' hI0 s, ExpArith.mPair_mUnpair hI0 s, hc,
      fun u hu hmem hall hlast ↦ hno u hu hmem ((hpref_iff hc u).mpr ⟨fun i hi ↦ ?_, hlast⟩)⟩
    obtain ⟨_, _, h1, h2⟩ := hall i hi; exact h1.trans h2.symm

private theorem childFails_mono {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {T : Set M} (hT : IsInfPrefixClosedTreeM M 𝒮 2 1 T)
    {b : L2Term 0} (hb : b.eval (M := M) Fin.elim0 < 2) {s h₁ h₂ : M} (hle : h₁ ≤ h₂)
    (hf : (childFailsF b).Holds (Fin.snoc (Fin.snoc Fin.elim0 s) h₁) ![T]) :
    (childFailsF b).Holds (Fin.snoc (Fin.snoc Fin.elim0 s) h₂) ![T] := by
  rw [holds_childFailsF_iff hI0 b hb] at hf ⊢
  refine ⟨hf.1, fun u₂ hu₂ hmem₂ hpref₂ ↦ ?_⟩
  let L₁ := ExpArith.mUnpair1 s + 1 + h₁; let u₁ := ExpArith.seqPrefix 1 u₂ L₁
  have hu₁ : u₁ < ExpArith.exp2 L₁ := by
    simpa [one_mul] using ExpArith.seqPrefix_lt hI0 (1 : M) u₂ L₁
  have hpref₁₂ : IsSeqPrefixM 1 (ExpArith.mPair L₁ u₁)
      (ExpArith.mPair (ExpArith.mUnpair1 s + 1 + h₂) u₂) := by
    rw [isSeqPrefixM_iff, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair1_mPair hI0,
      ExpArith.mUnpair2_mPair hI0, ExpArith.mUnpair2_mPair hI0]
    exact ⟨add_le_add_right hle _, fun i hi ↦ ExpArith.seqAt_seqPrefix hI0 hi⟩
  have hmem₁ := hT.2.2.1 _ _ (ExpArith.isCodedSeqM_mPair_binary hI0 hu₁) hmem₂ hpref₁₂
  have hpref₁ : IsSeqPrefixM 1
      (ExpArith.mPair (ExpArith.mUnpair1 s + 1)
        (ExpArith.mUnpair2 s + ExpArith.exp2 (ExpArith.mUnpair1 s) * b.eval Fin.elim0))
      (ExpArith.mPair L₁ u₁) := by
    rw [isSeqPrefixM_iff, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair1_mPair hI0,
      ExpArith.mUnpair2_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hpref₂ ⊢
    exact ⟨le_self_add, fun i hi ↦ by
      rw [hpref₂.2 i hi, ExpArith.seqAt_seqPrefix hI0 (lt_of_lt_of_le hi le_self_add)]⟩
  exact hf.2 u₁ hu₁ hmem₁ hpref₁

private noncomputable def stepBranch {M : Type*} [ExpArith M] (C : Set M) (s : M) : M := by
  classical
  exact if s ∈ C then
    ExpArith.mPair (ExpArith.mUnpair1 s + 1)
      (ExpArith.mUnpair2 s + ExpArith.exp2 (ExpArith.mUnpair1 s))
  else ExpArith.mPair (ExpArith.mUnpair1 s + 1) (ExpArith.mUnpair2 s)

private def stepBranchEqF : L2Formula 2 1 := L2Formula.bdExLe (fv 0) (L2Formula.bdExLe (fv 0)
  ((ExpArith.mPairEqFormula (fv 2) (fv 3) (fv 0)).and
    ((L2Formula.and (L2Formula.mem 0 (fv 0))
        (ExpArith.mPairEqFormula (.add (fv 2) .one) (.add (fv 3) (.exp2 (fv 2))) (fv 1))).or
      (L2Formula.and (L2Formula.not (L2Formula.mem 0 (fv 0)))
        (ExpArith.mPairEqFormula (.add (fv 2) .one) (fv 3) (fv 1))))))

private theorem isSigma0_stepBranchEqF : stepBranchEqF.IsSigma0 :=
  .bdExLe _ (.bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
    (.or (.and (.mem _ _) (ExpArith.isSigma0_mPairEqFormula _ _ _))
      (.and (.not (.mem _ _)) (ExpArith.isSigma0_mPairEqFormula _ _ _)))))

private theorem holds_stepBranchEqF_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (C : Set M) (s s' : M) :
    stepBranchEqF.Holds (Fin.snoc (Fin.snoc Fin.elim0 s) s') ![C] ↔ stepBranch C s = s' := by
  classical
  simp only [stepBranchEqF, L2Formula.holds_bdExLe, L2Formula.holds_and,
    ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_or, L2Formula.holds_mem,
    L2Formula.holds_not, L2Term.eval_add, L2Term.eval_one, L2Term.eval_exp2, eval_fv]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  constructor
  · rintro ⟨ℓ, _, c, _, hmp, hdisj⟩
    have hℓ : ℓ = ExpArith.mUnpair1 s := by rw [← hmp, ExpArith.mUnpair1_mPair hI0]
    have hc : c = ExpArith.mUnpair2 s := by rw [← hmp, ExpArith.mUnpair2_mPair hI0]
    subst hℓ hc; rcases hdisj with ⟨hsC, heq⟩ | ⟨hnC, heq⟩
    · change s ∈ C at hsC; simp [stepBranch, hsC, heq]
    · change s ∉ C at hnC; simp [stepBranch, hnC, heq]
  · rintro rfl
    refine ⟨ExpArith.mUnpair1 s, ExpArith.mUnpair1_le' hI0 s,
      ExpArith.mUnpair2 s, ExpArith.mUnpair2_le' hI0 s, ExpArith.mPair_mUnpair hI0 s, ?_⟩
    by_cases hsC : s ∈ C
    · exact Or.inl ⟨hsC, by simp [stepBranch, hsC]⟩
    · exact Or.inr ⟨hsC, by simp [stepBranch, hsC]⟩

private def isBranchTraceF : L2Formula 3 1 :=
  (L2Formula.lt (fv 2) (.exp2 (.mul (fv 1) (.add (fv 0) .one)))).and
    ((ExpArith.seqAtEqFormula (fv 1) (fv 2) .zero .zero).and (L2Formula.bdAllLt (fv 0)
      (L2Formula.bdExLt (.exp2 (fv 1)) (L2Formula.bdExLt (.exp2 (fv 1))
        ((ExpArith.seqAtEqFormula (fv 1) (fv 2) (fv 3) (fv 4)).and
          ((ExpArith.seqAtEqFormula (fv 1) (fv 2) (.add (fv 3) .one) (fv 5)).and
            (stepBranchEqF.renameVars (map₂ ⟨4, by omega⟩ ⟨5, by omega⟩))))))))

private theorem isSigma0_isBranchTraceF : isBranchTraceF.IsSigma0 :=
  .and (.lt _ _) (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _) (.bdAllLt _ (.bdExLt _
    (.bdExLt _ (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
      (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_stepBranchEqF.renameVars _)))))))

private theorem holds_isBranchTraceF_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (C : Set M) (N K tr : M) :
    isBranchTraceF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) K) tr) ![C] ↔
      tr < ExpArith.exp2 (K * (N + 1)) ∧ ExpArith.seqAt K tr 0 = 0 ∧
        ∀ i < N, stepBranch C (ExpArith.seqAt K tr i) = ExpArith.seqAt K tr (i + 1) := by
  simp only [isBranchTraceF, L2Formula.holds_and, L2Formula.holds_lt,
    ExpArith.holds_seqAtEqFormula_iff hI0, L2Formula.holds_bdAllLt, L2Formula.holds_bdExLt,
    L2Formula.holds_renameVars, L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_add,
    L2Term.eval_one, L2Term.eval_zero, eval_fv]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  have hvec (i s s' : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) K) tr) i) s) s' ∘
        map₂ ⟨4, by omega⟩ ⟨5, by omega⟩) = Fin.snoc (Fin.snoc Fin.elim0 s) s' := by
    ext j; fin_cases j <;> simp (discharger := omega) only [Function.comp_def, map₂_0, map₂_1,
      snoc_mk_lt, snoc_mk_last]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦
    imp_congr_right fun _ ↦ ⟨fun ⟨s, _, s', _, hs, hs', hst⟩ ↦ by
      rw [hvec, holds_stepBranchEqF_iff hI0] at hst; rwa [hs, hs'], fun hst ↦
      ⟨ExpArith.seqAt K tr i, ExpArith.seqAt_lt hI0 K tr i, ExpArith.seqAt K tr (i + 1),
        ExpArith.seqAt_lt hI0 K tr (i + 1), rfl, rfl, by
        rw [hvec, holds_stepBranchEqF_iff hI0]; exact hst⟩⟩

private theorem branchTrace_agree {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {C : Set M} {N₁ K₁ tr₁ N₂ K₂ tr₂ : M}
    (h₁ : isBranchTraceF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N₁) K₁) tr₁) ![C])
    (h₂ : isBranchTraceF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N₂) K₂) tr₂) ![C]) :
    ∀ t : M, t ≤ N₁ → t ≤ N₂ → ExpArith.seqAt K₁ tr₁ t = ExpArith.seqAt K₂ tr₂ t := by
  obtain ⟨_, h0₁, hstep₁⟩ := (holds_isBranchTraceF_iff hI0 C N₁ K₁ tr₁).mp h₁
  obtain ⟨_, h0₂, hstep₂⟩ := (holds_isBranchTraceF_iff hI0 C N₂ K₂ tr₂).mp h₂
  let φ : L2Formula 7 0 := .imp (.and (.le (fv 6) (fv 0)) (.le (fv 6) (fv 3)))
    (L2Formula.bdExLt (.exp2 (fv 1)) ((ExpArith.seqAtEqFormula (fv 1) (fv 2) (fv 6) (fv 7)).and
      (ExpArith.seqAtEqFormula (fv 4) (fv 5) (fv 6) (fv 7))))
  have hφ : φ.IsSigma0 := .imp (.and (.le _ _) (.le _ _)) (.bdExLt _
    (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _) (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)))
  let v0 : Fin 6 → M :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N₁) K₁) tr₁) N₂) K₂) tr₂
  have hev (t : M) : φ.Holds (Fin.snoc v0 t) Fin.elim0 ↔
      (t ≤ N₁ ∧ t ≤ N₂ → ExpArith.seqAt K₁ tr₁ t = ExpArith.seqAt K₂ tr₂ t) := by
    simp only [φ, L2Formula.holds_imp, L2Formula.holds_and, L2Formula.holds_le,
      L2Formula.holds_bdExLt, ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_exp2, eval_fv, v0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    exact imp_congr_right fun _ ↦ ⟨fun ⟨_, _, h1, h2⟩ ↦ h1.trans h2.symm,
      fun h ↦ ⟨ExpArith.seqAt K₁ tr₁ t, ExpArith.seqAt_lt hI0 K₁ tr₁ t, rfl, h.symm⟩⟩
  have hbase : φ.Holds (Fin.snoc v0 0) Fin.elim0 := (hev 0).mpr fun _ ↦ by rw [h0₁, h0₂]
  have hstep (t : M) (ht : φ.Holds (Fin.snoc v0 t) Fin.elim0) :
      φ.Holds (Fin.snoc v0 (t + 1)) Fin.elim0 := (hev (t + 1)).mpr fun ⟨ht1, ht2⟩ ↦ by
    have hn1 : t < N₁ := ExpArith.add_one_le_iff.mp ht1
    have hn2 : t < N₂ := ExpArith.add_one_le_iff.mp ht2
    rw [← hstep₁ t hn1, ← hstep₂ t hn2, (hev t).mp ht ⟨le_of_lt hn1, le_of_lt hn2⟩]
  exact fun t ht1 ht2 ↦ (hev t).mp
    (hI0 φ hφ v0 Fin.elim0 (fun j ↦ Fin.elim0 j) hbase hstep t) ⟨ht1, ht2⟩

private theorem branchTrace_code_inv {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {C : Set M} (hC : C ∈ 𝒮) {n K tr : M}
    (htr : isBranchTraceF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 n) K) tr) ![C]) :
    ∀ t ≤ n, ∃ c < ExpArith.exp2 t, ExpArith.seqAt K tr t = ExpArith.mPair t c ∧
      ∀ i < t, ExpArith.seqAt 1 c i =
        (by classical exact if ExpArith.seqAt K tr i ∈ C then 1 else 0) := by
  classical
  obtain ⟨_, h0, hstep_tr⟩ := (holds_isBranchTraceF_iff hI0 C n K tr).mp htr
  let φ : L2Formula 4 1 :=
    .imp (.le (fv 3) (fv 0)) (L2Formula.bdExLt (.exp2 (fv 3)) (L2Formula.bdExLt (.exp2 (fv 1))
      ((ExpArith.seqAtEqFormula (fv 1) (fv 2) (fv 3) (fv 5)).and
        ((ExpArith.mPairEqFormula (fv 3) (fv 4) (fv 5)).and
          (L2Formula.bdAllLt (fv 3) (L2Formula.bdExLt (.exp2 (fv 1))
            ((ExpArith.seqAtEqFormula (fv 1) (fv 2) (fv 6) (fv 7)).and
              ((L2Formula.imp (L2Formula.mem 0 (fv 7))
                  (ExpArith.seqAtEqFormula .one (fv 4) (fv 6) .one)).and
                (L2Formula.imp (L2Formula.not (L2Formula.mem 0 (fv 7)))
                  (ExpArith.seqAtEqFormula .one (fv 4) (fv 6) .zero))))))))))
  have hφ : φ.IsSigma0 := .imp (.le _ _) (.bdExLt _ (.bdExLt _
    (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _) (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
      (.bdAllLt _ (.bdExLt _ (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
        (.and (.imp (.mem _ _) (ExpArith.isSigma0_seqAtEqFormula _ _ _ _))
          (.imp (.not (.mem _ _)) (ExpArith.isSigma0_seqAtEqFormula _ _ _ _))))))))))
  let v0 : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 n) K) tr
  have hev (t : M) : φ.Holds (Fin.snoc v0 t) ![C] ↔
      (t ≤ n → ∃ c < ExpArith.exp2 t, ExpArith.seqAt K tr t = ExpArith.mPair t c ∧
        ∀ i < t, ExpArith.seqAt 1 c i = if ExpArith.seqAt K tr i ∈ C then 1 else 0) := by
    simp only [φ, L2Formula.holds_imp, L2Formula.holds_le, L2Formula.holds_bdExLt,
      L2Formula.holds_and, ExpArith.holds_seqAtEqFormula_iff hI0,
      ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_bdAllLt, L2Formula.holds_mem,
      L2Formula.holds_not, L2Term.eval_exp2, L2Term.eval_one, L2Term.eval_zero, eval_fv, v0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    refine imp_congr_right fun _ ↦ exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨s, _, hs, hmp, hall⟩; refine ⟨hs.trans hmp.symm, fun i hi ↦ ?_⟩
      obtain ⟨si, _, hsi, h1, h0'⟩ := hall i hi
      by_cases hmem : ExpArith.seqAt K tr i ∈ C
      · simp only [hmem, ↓reduceIte]
        exact h1 (by change ExpArith.seqAt K tr i ∈ C at *; rwa [← hsi])
      · simp only [hmem, ↓reduceIte]
        exact h0' (by change ExpArith.seqAt K tr i ∉ C at *; rwa [← hsi])
    · rintro ⟨hseq, hall⟩
      refine ⟨ExpArith.seqAt K tr t, ExpArith.seqAt_lt hI0 K tr t, rfl, hseq.symm,
        fun i hi ↦ ⟨ExpArith.seqAt K tr i, ExpArith.seqAt_lt hI0 K tr i, rfl,
          fun hm ↦ by change ExpArith.seqAt K tr i ∈ C at hm; simp [hall i hi, hm],
          fun hnm ↦ by change ExpArith.seqAt K tr i ∉ C at hnm; simp [hall i hi, hnm]⟩⟩
  have hbase : φ.Holds (Fin.snoc v0 0) ![C] := (hev 0).mpr fun _ ↦
    ⟨0, ExpArith.exp2_pos 0, by rw [h0, ExpArith.mPair_zero_zero],
      fun i hi ↦ absurd hi (not_lt_of_ge zero_le)⟩
  have hstep (t : M) (ht : φ.Holds (Fin.snoc v0 t) ![C]) :
      φ.Holds (Fin.snoc v0 (t + 1)) ![C] := (hev (t + 1)).mpr fun ht1 ↦ by
    have htn : t < n := ExpArith.add_one_le_iff.mp ht1
    obtain ⟨c, hc, hseq_t, hprev⟩ := (hev t).mp ht (le_of_lt htn)
    set val : M := if ExpArith.seqAt K tr t ∈ C then 1 else 0
    have hval : val < ExpArith.exp2 (1 : M) := by
      rw [ExpArith.exp2_one]; dsimp only [val]; split_ifs
      · rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1
      · exact ExpArith.two_pos
    have happ := ExpArith.seqAt_append hI0 (k := 1) (n := t) (code := c) (val := val)
      (by simpa [one_mul] using hc) hval
    rw [one_mul, one_mul] at happ
    refine ⟨c + ExpArith.exp2 t * val, happ.1, ?_, fun i hi ↦ ?_⟩
    · rw [← hstep_tr t htn, hseq_t]
      simp only [stepBranch, val, hseq_t, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
      split_ifs <;> simp
    · rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hlt | rfl
      · rw [happ.2.2 i hlt]; exact hprev i hlt
      · rw [happ.2.1]
  exact fun t ht ↦ (hev t).mp (hI0 φ hφ v0 ![C] (fun j ↦ by fin_cases j; exact hC) hbase hstep t) ht

private def hasExtPairF : L2Formula 2 1 :=
  L2Formula.bdExLt (.exp2 (fv 1)) ((ExpArith.mPairMemFormula 0 (fv 1) (fv 2)).and
    (L2Formula.bdExLe (fv 0) (L2Formula.bdExLe (fv 0)
      ((ExpArith.mPairEqFormula (fv 3) (fv 4) (fv 0)).and ((L2Formula.le (fv 3) (fv 1)).and
        (L2Formula.bdAllLt (fv 3) (L2Formula.bdExLt (.exp2 .one)
          ((ExpArith.seqAtEqFormula .one (fv 4) (fv 5) (fv 6)).and
            (ExpArith.seqAtEqFormula .one (fv 2) (fv 5) (fv 6))))))))))

private theorem isSigma0_hasExtPairF : hasExtPairF.IsSigma0 :=
  .bdExLt _ (.and (ExpArith.isSigma0_mPairMemFormula _ _ _) (.bdExLe _ (.bdExLe _
    (.and (ExpArith.isSigma0_mPairEqFormula _ _ _) (.and (.le _ _) (.bdAllLt _ (.bdExLt _
      (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
        (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)))))))))

private theorem holds_hasExtPairF_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (T : Set M) (s L : M) :
    hasExtPairF.Holds (Fin.snoc (Fin.snoc Fin.elim0 s) L) ![T] ↔
      ∃ u < ExpArith.exp2 L, ExpArith.mPair L u ∈ T ∧ IsSeqPrefixM 1 s (ExpArith.mPair L u) := by
  simp only [hasExtPairF, L2Formula.holds_bdExLt, L2Formula.holds_and,
    ExpArith.holds_mPairMemFormula_iff hI0, L2Formula.holds_bdExLe,
    ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_le, L2Formula.holds_bdAllLt,
    ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_exp2, L2Term.eval_one, eval_fv,
    ExpArith.exp2_one, isSeqPrefixM_iff]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨ℓ, _, c, _, hmp, hle, hall⟩
    rw [← hmp, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0,
      ExpArith.mUnpair1_mPair hI0 L u, ExpArith.mUnpair2_mPair hI0 L u]
    exact ⟨hle, fun i hi ↦ let ⟨_, _, h1, h2⟩ := hall i hi; h1.trans h2.symm⟩
  · rintro ⟨hle, hall⟩
    rw [ExpArith.mUnpair1_mPair hI0 L u] at hle; rw [ExpArith.mUnpair2_mPair hI0 L u] at hall
    refine ⟨ExpArith.mUnpair1 s, ExpArith.mUnpair1_le' hI0 s,
      ExpArith.mUnpair2 s, ExpArith.mUnpair2_le' hI0 s, ExpArith.mPair_mUnpair hI0 s, hle,
      fun i hi ↦ ⟨ExpArith.seqAt 1 (ExpArith.mUnpair2 s) i,
        by rw [← ExpArith.exp2_one (M := M)]; exact ExpArith.seqAt_lt hI0 _ _ _, rfl,
        (hall i hi).symm⟩⟩

private theorem isSeqPrefixM_child_of_eq {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {t c L u b : M} (hc : c < ExpArith.exp2 t)
    (hb : b < ExpArith.exp2 (1 : M)) (hL : t + 1 ≤ L)
    (hpref : IsSeqPrefixM 1 (ExpArith.mPair t c) (ExpArith.mPair L u))
    (hlast : ExpArith.seqAt 1 u t = b) :
    IsSeqPrefixM 1 (ExpArith.mPair (t + 1) (c + ExpArith.exp2 t * b)) (ExpArith.mPair L u) := by
  have happ := ExpArith.seqAt_append hI0 (k := 1) (n := t) (code := c) (val := b)
    (by simpa [one_mul] using hc) hb
  rw [one_mul] at happ
  rw [isSeqPrefixM_iff, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair1_mPair hI0,
    ExpArith.mUnpair2_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hpref ⊢
  refine ⟨hL, fun i hi ↦ ?_⟩
  rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hlt | rfl
  · rw [happ.2.2 i hlt]; exact hpref.2 i hlt
  · rw [happ.2.1, hlast]

private theorem not_both_childFails {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {T : Set M} {t c h u : M} (hc : c < ExpArith.exp2 t)
    (hu : u < ExpArith.exp2 (t + 1 + h)) (hmem : ExpArith.mPair (t + 1 + h) u ∈ T)
    (hpref : IsSeqPrefixM 1 (ExpArith.mPair t c) (ExpArith.mPair (t + 1 + h) u)) :
    ¬ ((childFailsF .zero).Holds (Fin.snoc (Fin.snoc Fin.elim0 (ExpArith.mPair t c)) h) ![T] ∧
      (childFailsF .one).Holds (Fin.snoc (Fin.snoc Fin.elim0 (ExpArith.mPair t c)) h) ![T]) := by
  rintro ⟨hf0, hf1⟩
  have h0' := (holds_childFailsF_iff hI0 .zero (by rw [L2Term.eval_zero]; exact ExpArith.two_pos)
    T (ExpArith.mPair t c) h).mp hf0
  have h1' := (holds_childFailsF_iff hI0 .one
    (by rw [L2Term.eval_one, ← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)
    T (ExpArith.mPair t c) h).mp hf1
  rcases ExpArith.eq_zero_or_one_of_lt_two (by
      rw [← ExpArith.exp2_one (M := M)]; exact ExpArith.seqAt_lt hI0 1 u t) with hbit0 | hbit1
  · refine h0'.2 u (by rwa [ExpArith.mUnpair1_mPair hI0]) (by rwa [ExpArith.mUnpair1_mPair hI0]) ?_
    rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0, L2Term.eval_zero]
    exact isSeqPrefixM_child_of_eq hI0 hc (ExpArith.exp2_pos 1) le_self_add hpref hbit0
  · refine h1'.2 u (by rwa [ExpArith.mUnpair1_mPair hI0]) (by rwa [ExpArith.mUnpair1_mPair hI0]) ?_
    rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0, L2Term.eval_one]
    exact isSeqPrefixM_child_of_eq hI0 hc
      (by rw [ExpArith.exp2_one, ← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)
      le_self_add hpref hbit1

private theorem branchTrace_infExt {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (hI1 : ModelsISigma 1 M 𝒮) {T C : Set M}
    (hT : IsInfPrefixClosedTreeM M 𝒮 2 1 T) (hC : C ∈ 𝒮)
    (hsep0 : ∀ s : M, ((childFailsF .zero).and (childFailsF .one).not).ex.Holds
      (Fin.snoc Fin.elim0 s) ![T] → s ∈ C)
    (hsep1 : ∀ s : M, ((childFailsF .one).and (childFailsF .zero).not).ex.Holds
      (Fin.snoc Fin.elim0 s) ![T] → s ∉ C)
    {n K tr : M}
    (htr : isBranchTraceF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 n) K) tr) ![C]) :
    ∀ t ≤ n, ∀ h : M, ∃ u < ExpArith.exp2 (t + h),
      ExpArith.mPair (t + h) u ∈ T ∧
      IsSeqPrefixM 1 (ExpArith.seqAt K tr t) (ExpArith.mPair (t + h) u) := by
  have hIP1 : ModelsIPi 1 M 𝒮 := (modelsISigma_one_iff_modelsIPi_one hI0).mp hI1
  obtain ⟨_, h0, hstep_tr⟩ := (holds_isBranchTraceF_iff hI0 C n K tr).mp htr
  have hcode_tr := branchTrace_code_inv hI0 hC htr
  let Φ' : L2Formula 4 1 := (L2Formula.imp (.le (fv 3) (fv 0)) (L2Formula.bdExLt (.exp2 (fv 1))
    ((ExpArith.seqAtEqFormula (fv 1) (fv 2) (fv 3) (fv 5)).and
      (L2Formula.substVars ![fv 5, .add (fv 3) (fv 4)] hasExtPairF)))).all
  have hΦ' : Φ'.IsPi 1 := .all_isSigma0 (.imp (.le _ _) (.bdExLt _
    (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_hasExtPairF.substVars _))))
  let v0 : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 n) K) tr
  have hev (t : M) : Φ'.Holds (Fin.snoc v0 t) ![T] ↔
      (∀ h : M, t ≤ n → ∃ u < ExpArith.exp2 (t + h),
        ExpArith.mPair (t + h) u ∈ T ∧
        IsSeqPrefixM 1 (ExpArith.seqAt K tr t) (ExpArith.mPair (t + h) u)) := by
    simp only [Φ', L2Formula.holds_all, L2Formula.holds_imp, L2Formula.holds_le,
      L2Formula.holds_bdExLt, L2Formula.holds_and, ExpArith.holds_seqAtEqFormula_iff hI0,
      L2Formula.holds_substVars, L2Term.eval_exp2, eval_fv, v0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    refine forall_congr' fun h ↦ imp_congr_right fun _ ↦ ?_
    have hvec (s : M) : (fun i : Fin 2 ↦ (![fv 5, .add (fv 3) (fv 4)] i).eval
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 n) K) tr) t) h |>
          fun w ↦ Fin.snoc w s)) = Fin.snoc (Fin.snoc Fin.elim0 s) (t + h) := by
      ext i; fin_cases i
      · change (fv 5).eval _ = s; simp (discharger := omega) only [eval_fv, snoc_mk_last]
      · change ((fv 3).add (fv 4)).eval _ = t + h
        simp (discharger := omega) only [L2Term.eval_add, eval_fv, snoc_mk_lt, snoc_mk_last]
    constructor
    · rintro ⟨s, _, hs, hext⟩; rw [hvec, holds_hasExtPairF_iff hI0] at hext; rwa [hs]
    · intro hext; refine ⟨ExpArith.seqAt K tr t, ExpArith.seqAt_lt hI0 K tr t, rfl, ?_⟩
      rw [hvec, holds_hasExtPairF_iff hI0]; exact hext
  have hbase : Φ'.Holds (Fin.snoc v0 0) ![T] := (hev 0).mpr fun h _ ↦ by
    obtain ⟨p, hpT, hnp⟩ := hT.2.2.2 (0 + h)
    have htr_pref := ExpArith.isSeqPrefixM_mPair_seqPrefix hI0 (n := 0 + h) (p := p) hnp
    refine ⟨ExpArith.seqPrefix 1 (ExpArith.mUnpair2 p) (0 + h),
      by simpa [one_mul] using ExpArith.seqPrefix_lt hI0 (1 : M) (ExpArith.mUnpair2 p) (0 + h),
      hT.2.2.1 _ p htr_pref.1 hpT htr_pref.2, ?_⟩
    rw [h0, isSeqPrefixM_iff, ← ExpArith.mPair_zero_zero (M := M), ExpArith.mUnpair1_mPair hI0]
    exact ⟨zero_le, fun i hi ↦ absurd hi (not_lt_of_ge zero_le)⟩
  have hstep (t : M) (ht : Φ'.Holds (Fin.snoc v0 t) ![T]) :
      Φ'.Holds (Fin.snoc v0 (t + 1)) ![T] := (hev (t + 1)).mpr fun h ht1 ↦ by
    have htn : t < n := ExpArith.add_one_le_iff.mp ht1
    obtain ⟨c, hc, hseq_t, _⟩ := hcode_tr t (le_of_lt htn)
    set s : M := ExpArith.seqAt K tr t
    have hs_coded : IsCodedSeqM (2 : M) 1 s := hseq_t ▸ ExpArith.isCodedSeqM_mPair_binary hI0 hc
    have hIH := (hev t).mp ht (1 + h) (le_of_lt htn)
    rw [← add_assoc t 1 h] at hIH
    obtain ⟨u_ih, hu_ih, hmem_ih, hpref_ih⟩ := hIH
    change IsSeqPrefixM 1 s _ at hpref_ih; rw [hseq_t] at hpref_ih
    have hnot_both := not_both_childFails hI0 hc hu_ih hmem_ih hpref_ih
    rw [← hseq_t] at hnot_both
    have hs_u1 : ExpArith.mUnpair1 s = t := by rw [hseq_t, ExpArith.mUnpair1_mPair hI0]
    have hs_u2 : ExpArith.mUnpair2 s = c := by rw [hseq_t, ExpArith.mUnpair2_mPair hI0]
    by_contra hno
    by_cases hsC : s ∈ C
    · have hf1 : (childFailsF .one).Holds (Fin.snoc (Fin.snoc Fin.elim0 s) h) ![T] := by
        rw [holds_childFailsF_iff hI0 .one
          (by rw [L2Term.eval_one, ← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)]
        refine ⟨hs_coded, fun u hu hmem hpref ↦ hno ⟨u, by rwa [hs_u1] at hu,
          by rwa [hs_u1] at hmem, ?_⟩⟩
        have hst : stepBranch C s = ExpArith.seqAt K tr (t + 1) := hstep_tr t htn
        rw [← hst]; simp only [stepBranch, hsC, ↓reduceIte, hs_u1, hs_u2]
        rw [hs_u1, hs_u2, L2Term.eval_one, mul_one] at hpref; exact hpref
      exact hsep1 s ((L2Formula.holds_ex _ _ _).mpr ⟨h, by
        simp only [L2Formula.holds_and, L2Formula.holds_not]
        exact ⟨hf1, fun hf0 ↦ hnot_both ⟨hf0, hf1⟩⟩⟩) hsC
    · have hf0 : (childFailsF .zero).Holds (Fin.snoc (Fin.snoc Fin.elim0 s) h) ![T] := by
        rw [holds_childFailsF_iff hI0 .zero (by rw [L2Term.eval_zero]; exact ExpArith.two_pos)]
        refine ⟨hs_coded, fun u hu hmem hpref ↦ hno ⟨u, by rwa [hs_u1] at hu,
          by rwa [hs_u1] at hmem, ?_⟩⟩
        have hst : stepBranch C s = ExpArith.seqAt K tr (t + 1) := hstep_tr t htn
        rw [← hst]; simp only [stepBranch, hsC, ↓reduceIte, hs_u1, hs_u2]
        rw [hs_u1, hs_u2, L2Term.eval_zero, mul_zero, add_zero] at hpref; exact hpref
      exact hsC (hsep0 s ((L2Formula.holds_ex _ _ _).mpr ⟨h, by
        simp only [L2Formula.holds_and, L2Formula.holds_not]
        exact ⟨hf0, fun hf1 ↦ hnot_both ⟨hf0, hf1⟩⟩⟩))
  exact fun t ht h ↦ (hev t).mp
    (hIP1 Φ' hΦ' v0 ![T] (fun j ↦ by fin_cases j; exact hT.1) hbase hstep t) h ht

private theorem branchFun_isCodedFun {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hRCA : ModelsRCA0Star M 𝒮) {C : Set M} (hC : C ∈ 𝒮)
    (hex_tr : ∀ N : M, ∃ K tr : M,
      isBranchTraceF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) K) tr) ![C])
    (node : M → M)
    (hnode_eq : ∀ {N K tr : M},
      isBranchTraceF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) K) tr) ![C] →
      ∀ x ≤ N, node x = ExpArith.seqAt K tr x) :
    IsCodedFun M 𝒮 (fun x ↦ by classical exact if node x ∈ C then 1 else 0) := by
  classical
  have hI0 : ModelsISigma 0 M 𝒮 := hRCA.1
  let f : M → M := fun x ↦ if node x ∈ C then 1 else 0
  let ren := map₃ (⟨0, by omega⟩ : Fin 4) ⟨2, by omega⟩ ⟨3, by omega⟩
  let check : L2Formula 5 1 := ((L2Formula.mem 0 (fv 4)).and (.eq (fv 1) .one)).or
    ((L2Formula.not (L2Formula.mem 0 (fv 4))).and (.eq (fv 1) .zero))
  have hcheck : check.IsSigma0 :=
    .or (.and (.mem _ _) (.eq _ _)) (.and (.not (.mem _ _)) (.eq _ _))
  let fGrS : L2Formula 2 1 := (isBranchTraceF.renameVars ren |>.and (L2Formula.bdExLt (.exp2 (fv 2))
    ((ExpArith.seqAtEqFormula (fv 2) (fv 3) (fv 0) (fv 4)).and check))).ex.ex
  let fGrP : L2Formula 2 1 := (L2Formula.imp (isBranchTraceF.renameVars ren)
    (L2Formula.bdAllLt (.exp2 (fv 2))
      (L2Formula.imp (ExpArith.seqAtEqFormula (fv 2) (fv 3) (fv 0) (fv 4)) check))).all.all
  have hvec (x y K tr : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 x) y) K) tr ∘ ren) =
      Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 x) K) tr := by
    ext i; fin_cases i <;> simp (discharger := omega) only [Function.comp_def, ren, map₃_0,
      map₃_1, map₃_2, snoc_mk_lt, snoc_mk_last]
  have hchk_ev (x y K tr s : M) :
      check.Holds (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 x) y) K) tr) s)
        ![C] ↔ ((s ∈ C ∧ y = 1) ∨ (s ∉ C ∧ y = 0)) := by
    simp only [check, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_mem,
      L2Formula.holds_not, L2Formula.holds_eq, L2Term.eval_one, L2Term.eval_zero, eval_fv]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]; rfl
  have hfGrS_ev (x y : M) : fGrS.Holds (Fin.snoc (Fin.snoc Fin.elim0 x) y) ![C] ↔ f x = y := by
    simp only [fGrS, L2Formula.holds_ex, L2Formula.holds_and, L2Formula.holds_renameVars,
      L2Formula.holds_bdExLt, ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_exp2, eval_fv,
      hvec, hchk_ev]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    constructor
    · rintro ⟨K, tr, htr, s, _, hs, hdisj⟩
      have hsn : s = node x := hs.symm.trans (hnode_eq htr x le_rfl).symm
      subst hsn; rcases hdisj with ⟨hm, rfl⟩ | ⟨hnm, rfl⟩
      · simp [f, hm]
      · simp [f, hnm]
    · rintro rfl
      have htr := Classical.choose_spec (Classical.choose_spec (hex_tr x))
      have hnd := (hnode_eq htr x le_rfl).symm
      refine ⟨Classical.choose (hex_tr x), Classical.choose (Classical.choose_spec (hex_tr x)),
        htr, node x, hnd ▸ ExpArith.seqAt_lt hI0 _ _ _, hnd, ?_⟩
      by_cases hm : node x ∈ C
      · exact Or.inl ⟨hm, by simp [f, hm]⟩
      · exact Or.inr ⟨hm, by simp [f, hm]⟩
  have hfGrP_ev (x y : M) : fGrS.Holds (Fin.snoc (Fin.snoc Fin.elim0 x) y) ![C] ↔
      fGrP.Holds (Fin.snoc (Fin.snoc Fin.elim0 x) y) ![C] := by
    rw [hfGrS_ev]
    simp only [fGrP, L2Formula.holds_all, L2Formula.holds_imp, L2Formula.holds_renameVars,
      L2Formula.holds_bdAllLt, ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_exp2, eval_fv,
      hvec, hchk_ev]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    constructor
    · rintro rfl K tr htr s _ hs; rw [← hs, ← hnode_eq htr x le_rfl]
      by_cases hm : node x ∈ C
      · exact Or.inl ⟨hm, by simp [f, hm]⟩
      · exact Or.inr ⟨hm, by simp [f, hm]⟩
    · intro hall
      have htr := Classical.choose_spec (Classical.choose_spec (hex_tr x))
      have hnd := (hnode_eq htr x le_rfl).symm
      rcases hall (Classical.choose (hex_tr x))
          (Classical.choose (Classical.choose_spec (hex_tr x))) htr (node x)
          (hnd ▸ ExpArith.seqAt_lt hI0 _ _ _) hnd with ⟨hm, hy⟩ | ⟨hnm, hy⟩
      · simp [f, hm, hy]
      · simp [f, hnm, hy]
  exact hRCA.isCodedFun_of_delta1 fGrS fGrP
    (L2Formula.IsSigma.ex_isSigma0 (.and (isSigma0_isBranchTraceF.renameVars _) (.bdExLt _
      (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _) hcheck)))).ex
    (L2Formula.IsPi.all_isSigma0 (.imp (isSigma0_isBranchTraceF.renameVars _) (.bdAllLt _
      (.imp (ExpArith.isSigma0_seqAtEqFormula _ _ _ _) hcheck)))).all
    Fin.elim0 ![C] (fun j ↦ by fin_cases j; exact hC) f hfGrS_ev hfGrP_ev

/-- Over $\mathsf{RCA}_0$, $\Sigma^0_1$-separation implies Weak König's Lemma
(`ModelsRCA0 M 𝒮 → ModelsSigma1Sep M 𝒮 → ModelsWKL0 M 𝒮`). -/
theorem ModelsSigma1Sep.modelsWKL0 {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hRCA : ModelsRCA0 M 𝒮) (hSep : ModelsSigma1Sep M 𝒮) : ModelsWKL0 M 𝒮 := by
  classical
  have hI0 : ModelsISigma 0 M 𝒮 := hRCA.1.1
  refine ⟨hRCA, fun T hT ↦ ?_⟩
  let race₀ : L2Formula 1 1 := ((childFailsF .zero).and (childFailsF .one).not).ex
  let race₁ : L2Formula 1 1 := ((childFailsF .one).and (childFailsF .zero).not).ex
  have hrace₀ : race₀.IsSigma 1 :=
    .ex_isSigma0 (.and (isSigma0_childFailsF .zero) (isSigma0_childFailsF .one).not)
  have hrace₁ : race₁.IsSigma 1 :=
    .ex_isSigma0 (.and (isSigma0_childFailsF .one) (isSigma0_childFailsF .zero).not)
  have hdisj : ∀ s : M, ¬ (race₀.Holds (Fin.snoc Fin.elim0 s) ![T] ∧
      race₁.Holds (Fin.snoc Fin.elim0 s) ![T]) := by
    rintro s ⟨h0, h1⟩
    simp only [race₀, race₁, L2Formula.holds_ex, L2Formula.holds_and, L2Formula.holds_not] at h0 h1
    obtain ⟨h₀, hf0, hnf1⟩ := h0; obtain ⟨h₁, hf1, hnf0⟩ := h1
    rcases le_total h₀ h₁ with hle | hle
    · exact hnf0 (childFails_mono hI0 hT (by rw [L2Term.eval_zero]; exact ExpArith.two_pos) hle hf0)
    · exact hnf1 (childFails_mono hI0 hT
        (by rw [L2Term.eval_one, ← one_add_one_eq_two]; exact ExpArith.lt_add_one 1) hle hf1)
  obtain ⟨C, hC, hC_sep⟩ := hSep race₀ race₁ hrace₀ hrace₁ Fin.elim0 ![T]
    (fun j ↦ by fin_cases j; exact hT.1) hdisj
  have hstep_coded : IsCodedFun M 𝒮 (fun p ↦ stepBranch C (ExpArith.mUnpair2 p)) := by
    let gr : L2Formula 2 1 := L2Formula.bdExLe (fv 0) (L2Formula.bdExLe (fv 0)
      ((ExpArith.mPairEqFormula (fv 2) (fv 3) (fv 0)).and
        (stepBranchEqF.renameVars (map₂ ⟨3, by omega⟩ ⟨1, by omega⟩))))
    refine hRCA.1.isCodedFun_of_isSigma0 gr
      (.bdExLe _ (.bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
        (isSigma0_stepBranchEqF.renameVars _)))) Fin.elim0 ![C] (fun j ↦ by fin_cases j; exact hC)
      (fun p ↦ stepBranch C (ExpArith.mUnpair2 p)) fun p z ↦ ?_
    simp only [gr, L2Formula.holds_bdExLe, L2Formula.holds_and,
      ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_renameVars, eval_fv]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    have hvec (a b : M) : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 p) z) a) b ∘
        map₂ ⟨3, by omega⟩ ⟨1, by omega⟩) = Fin.snoc (Fin.snoc Fin.elim0 b) z := by
      ext i; fin_cases i <;> simp (discharger := omega) only [Function.comp_def, map₂_0, map₂_1,
        snoc_mk_lt, snoc_mk_last]
    constructor
    · rintro ⟨a, _, b, _, hmp, hst⟩; rw [hvec, holds_stepBranchEqF_iff hI0] at hst
      rwa [← hmp, ExpArith.mUnpair2_mPair hI0]
    · rintro rfl
      refine ⟨ExpArith.mUnpair1 p, ExpArith.mUnpair1_le' hI0 p,
        ExpArith.mUnpair2 p, ExpArith.mUnpair2_le' hI0 p, ExpArith.mPair_mUnpair hI0 p, ?_⟩
      rw [hvec, holds_stepBranchEqF_iff hI0]
  have hex_tr (N : M) : ∃ K tr : M,
      isBranchTraceF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) K) tr) ![C] := by
    obtain ⟨K, tr, htr1, htr2, htr3⟩ :=
      hRCA.exists_primRec_trace (fun _ s ↦ stepBranch C s) hstep_coded 0 N
    exact ⟨K, tr, (holds_isBranchTraceF_iff hI0 C N K tr).mpr
      ⟨htr1, htr2, fun i hi ↦ (htr3 i hi).symm⟩⟩
  let node : M → M := fun x ↦ ExpArith.seqAt (Classical.choose (hex_tr x))
    (Classical.choose (Classical.choose_spec (hex_tr x))) x
  have hnode_eq {N K tr : M}
      (htr : isBranchTraceF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) K) tr) ![C])
      (x : M) (hx : x ≤ N) : node x = ExpArith.seqAt K tr x :=
    branchTrace_agree hI0 (Classical.choose_spec (Classical.choose_spec (hex_tr x))) htr x le_rfl hx
  let f : M → M := fun x ↦ if node x ∈ C then 1 else 0
  refine ⟨f, branchFun_isCodedFun hRCA.1 hC hex_tr node @hnode_eq, fun x ↦ ?_, fun n ↦ ?_⟩
  · dsimp only [f]; split_ifs
    · rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1
    · exact ExpArith.two_pos
  · obtain ⟨K, tr, htr⟩ := hex_tr n
    obtain ⟨c, hc, hseq_n, hbits⟩ := branchTrace_code_inv hI0 hC htr n le_rfl
    have hext := branchTrace_infExt hI0 hRCA.2 hT hC (fun s hs ↦ (hC_sep s).1 hs)
      (fun s hs ↦ (hC_sep s).2 hs) htr n le_rfl 0
    rw [add_zero, hseq_n] at hext
    obtain ⟨u, hu, hmem, hpref⟩ := hext
    rw [isSeqPrefixM_iff, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0,
      ExpArith.mUnpair2_mPair hI0] at hpref
    have hcu : c = u := ExpArith.seqAt_ext hI0 (by simpa [one_mul] using hc)
      (by simpa [one_mul] using hu) hpref.2
    refine ⟨c, hc, fun i hi ↦ ?_, hcu ▸ hmem⟩
    exact (hbits i hi).trans (by rw [← hnode_eq htr i (le_of_lt hi)])

/-- Over $\mathsf{RCA}_0$, Weak König's Lemma is equivalent to $\Sigma^0_1$-separation
(`ModelsWKL0 M 𝒮 ↔ ModelsSigma1Sep M 𝒮`). -/
theorem modelsWKL0_iff_modelsSigma1Sep {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hRCA : ModelsRCA0 M 𝒮) : ModelsWKL0 M 𝒮 ↔ ModelsSigma1Sep M 𝒮 :=
  ⟨fun hWKL ↦ hWKL.modelsSigma1Sep, fun hSep ↦ hSep.modelsWKL0 hRCA⟩

end Sigma1SepToWKL0

section OmegaModelsAndWitnesses

private def natPairEqFormula {m k : ℕ} (ta tb tp : L2Term m) : L2Formula m k :=
  (L2Formula.and (.lt ta tb) (.eq tp (.add (.mul tb tb) ta))).or
    (.and (.le tb ta) (.eq tp (.add (.add (.mul ta ta) ta) tb)))

private theorem isSigma0_natPairEqFormula {m k : ℕ} (ta tb tp : L2Term m) :
    (natPairEqFormula (k := k) ta tb tp).IsSigma0 :=
  .or (.and (.lt _ _) (.eq _ _)) (.and (.le _ _) (.eq _ _))

private theorem holds_natPairEqFormula_iff {m k : ℕ} (ta tb tp : L2Term m) (v : Fin m → ℕ)
    (S : Fin k → Set ℕ) :
    (natPairEqFormula ta tb tp).Holds v S ↔ Nat.pair (ta.eval v) (tb.eval v) = tp.eval v := by
  simp only [natPairEqFormula, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_le, L2Formula.holds_eq, L2Term.eval_add, L2Term.eval_mul, Nat.pair]
  split_ifs with h
  · exact ⟨fun h' ↦ h'.elim (fun h1 ↦ h1.2.symm) (fun h2 ↦ absurd h (not_lt_of_ge h2.1)),
      fun heq ↦ Or.inl ⟨h, heq.symm⟩⟩
  · exact ⟨fun h' ↦ h'.elim (fun h1 ↦ absurd h1.1 h) (fun h2 ↦ h2.2.symm),
      fun heq ↦ Or.inr ⟨not_lt.mp h, heq.symm⟩⟩

private theorem primrec_mPair_nat : Primrec₂ (ExpArith.mPair : ℕ → ℕ → ℕ) := by
  have h : (fun a b : ℕ ↦ ((a + b) * (a + b + 1)) / 2 + b) = ExpArith.mPair := by
    ext a b; rw [ExpArith.mPair_def, ExpArith.divM_nat (by decide)]
  rw [← h]
  exact (Primrec.nat_add.comp (Primrec.nat_div.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)))
    (Primrec.const 2)) Primrec.snd).to₂

private theorem computable_mUnpair_nat :
    Computable (fun p : ℕ ↦ (ExpArith.mUnpair1 p, ExpArith.mUnpair2 p)) := by
  classical
  have hP : ComputablePred (fun q : ℕ × ℕ ↦ ExpArith.mPair q.2.unpair.1 q.2.unpair.2 = q.1) :=
    (Primrec.eq.comp (primrec_mPair_nat.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))) Primrec.fst).computablePred
  have hex : ∀ p : ℕ, ∃ u : ℕ, ExpArith.mPair u.unpair.1 u.unpair.2 = p := fun p ↦ by
    obtain ⟨x, y, _, _, hmp⟩ := ExpArith.exists_mPair_eq (modelsISigma_nat 0 ∅) p
    exact ⟨Nat.pair x y, by simpa using hmp⟩
  let idx : ℕ → ℕ := fun p ↦ Nat.find (hex p)
  refine (Primrec.unpair.to_comp.comp (Computable.find hP hex)).of_eq fun p ↦ ?_
  have hspec : ExpArith.mPair (idx p).unpair.1 (idx p).unpair.2 =
      ExpArith.mPair (ExpArith.mUnpair1 p) (ExpArith.mUnpair2 p) :=
    (Nat.find_spec (hex p)).trans (ExpArith.mPair_mUnpair (modelsISigma_nat 0 ∅) p).symm
  obtain ⟨h1, h2⟩ := ExpArith.mPair_injective (modelsISigma_nat 0 ∅) hspec
  exact Prod.ext h1 h2

private theorem primrec_two_pow' : Primrec (fun n : ℕ ↦ 2 ^ n) :=
  (Primrec.nat_iff.2 Nat.Primrec.pow).comp
    (Primrec₂.natPair.comp (Primrec.const 2) Primrec.id) |>.of_eq fun n ↦ by simp

private theorem primrec_seqAt1_nat : Primrec₂ (ExpArith.seqAt 1 : ℕ → ℕ → ℕ) := by
  have h : (fun c i : ℕ ↦ (c / 2 ^ i) % 2) = ExpArith.seqAt 1 := by
    ext c i; rw [ExpArith.seqAt_def, one_mul, ExpArith.exp2_one,
      (by rfl : ExpArith.exp2 i = 2 ^ i), ExpArith.divM_nat (Nat.two_pow_pos i),
      ExpArith.modM_nat (by decide)]
  rw [← h]
  exact (Primrec.nat_mod.comp
    (Primrec.nat_div.comp Primrec.fst (primrec_two_pow'.comp Primrec.snd))
    (Primrec.const 2)).to₂

/-- In any Turing ideal $\mathcal{S} \subseteq \mathcal{P}(\mathbb{N})$, internal Cantor-pair
function coding `IsCodedFun ℕ 𝒮 f` coincides with `IsCodedFunction 𝒮 f`. -/
theorem isCodedFun_nat_iff_isCodedFunction {𝒮 : Set (Set ℕ)} (hT : IsTuringIdeal 𝒮)
    {f : ℕ → ℕ} : IsCodedFun ℕ 𝒮 f ↔ IsCodedFunction 𝒮 f := by
  constructor
  · intro hf; rw [isCodedFun_iff] at hf
    have hred : (· ∈ cantorGraph f) ≤₀ (· ∈ {p : ℕ | ∃ x : ℕ, p = ExpArith.mPair x (f x)}) := by
      refine ⟨fun p ↦ ExpArith.mPair p.unpair.1 p.unpair.2,
        (primrec_mPair_nat.comp (Primrec.fst.comp Primrec.unpair)
          (Primrec.snd.comp Primrec.unpair)).to_comp, fun p ↦ ?_⟩
      dsimp only; rw [mem_cantorGraph_iff, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ ⟨p.unpair.1, by rw [h]⟩, fun ⟨x, hx⟩ ↦ ?_⟩
      obtain ⟨rfl, hfx⟩ := ExpArith.mPair_injective (modelsISigma_nat 0 ∅) hx; exact hfx.symm
    exact hT.mem_of_manyOneReducible hf hred
  · intro hf
    have hRCA : ModelsRCA0 ℕ 𝒮 := modelsRCA0_nat_iff_isTuringIdeal.mpr hT
    let bnd : L2Term 2 := .mul (.add (.add (fv 0) (fv 1)) .one) (.add (.add (fv 0) (fv 1)) .one)
    let gr : L2Formula 2 1 :=
      L2Formula.bdExLe bnd ((natPairEqFormula (fv 0) (fv 1) (fv 2)).and (.mem 0 (fv 2)))
    refine hRCA.1.isCodedFun_of_isSigma0 gr
      (.bdExLe _ (.and (isSigma0_natPairEqFormula _ _ _) (.mem _ _))) Fin.elim0 ![cantorGraph f]
      (fun j ↦ by fin_cases j; exact hf) f fun x y ↦ ?_
    simp only [gr, bnd, L2Formula.holds_bdExLe, L2Formula.holds_and, holds_natPairEqFormula_iff,
      L2Formula.holds_mem, L2Term.eval_mul, L2Term.eval_add, L2Term.eval_one, eval_fv,
      Matrix.cons_val_zero]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    constructor
    · rintro ⟨p, _, rfl, hp⟩; exact pair_mem_cantorGraph_iff.mp hp
    · rintro rfl; refine ⟨Nat.pair x (f x), ?_, rfl, pair_apply_mem_cantorGraph f x⟩
      simp only [Nat.pair]; split_ifs <;> nlinarith

/-- Characterization of `ModelsWKL0 ℕ 𝒮` on the standard natural numbers in terms of Turing ideals
and `IsInfPrefixClosedTreeM ℕ 𝒮 2 1`. -/
theorem modelsWKL0_nat_iff_isInfPrefixClosedTreeM {𝒮 : Set (Set ℕ)} :
    ModelsWKL0 ℕ 𝒮 ↔
      IsTuringIdeal 𝒮 ∧
        ∀ T : Set ℕ, IsInfPrefixClosedTreeM ℕ 𝒮 2 1 T →
          ∃ f : ℕ → ℕ, IsCodedFunction 𝒮 f ∧ (∀ x : ℕ, f x < 2) ∧
            ∀ n : ℕ, ∃ c < 2 ^ n,
              (∀ i < n, ExpArith.seqAt 1 c i = f i) ∧ ExpArith.mPair n c ∈ T := by
  rw [modelsWKL0_iff, modelsRCA0_nat_iff_isTuringIdeal]
  constructor
  · rintro ⟨hT, hW⟩; refine ⟨hT, fun T hTree ↦ ?_⟩
    obtain ⟨f, hf, hlt, hbr⟩ := hW T hTree
    exact ⟨f, (isCodedFun_nat_iff_isCodedFunction hT).mp hf, hlt, hbr⟩
  · rintro ⟨hT, hW⟩; refine ⟨hT, fun T hTree ↦ ?_⟩
    obtain ⟨f, hf, hlt, hbr⟩ := hW T hTree
    exact ⟨f, (isCodedFun_nat_iff_isCodedFunction hT).mpr hf, hlt, hbr⟩

private def binCodeList : List ℕ → ℕ
  | [] => 0
  | b :: σ => b + 2 * binCodeList σ

private theorem binCodeList_lt {σ : List ℕ} (hσ : ∀ x ∈ σ, x < 2) :
    binCodeList σ < 2 ^ σ.length := by
  induction σ with
  | nil => simp [binCodeList]
  | cons b σ ih =>
    have hb : b < 2 := hσ b List.mem_cons_self
    have ih' := ih fun x hx ↦ hσ x (List.mem_cons_of_mem b hx)
    simp only [binCodeList, List.length_cons, pow_succ']; omega

private theorem seqAt_binCodeList {σ : List ℕ} (hσ : ∀ x ∈ σ, x < 2) {i : ℕ}
    (hi : i < σ.length) : ExpArith.seqAt 1 (binCodeList σ) i = σ.getD i 0 := by
  induction σ generalizing i with
  | nil => simp at hi
  | cons b σ ih =>
    have hb : b < 2 := hσ b List.mem_cons_self
    have hσ' : ∀ x ∈ σ, x < 2 := fun x hx ↦ hσ x (List.mem_cons_of_mem b hx)
    cases i with
    | zero =>
      rw [ExpArith.seqAt_def, one_mul, ExpArith.exp2_one, ExpArith.exp2_zero,
        ExpArith.divM_nat (by decide), ExpArith.modM_nat (by decide)]
      simp [binCodeList, Nat.mod_eq_of_lt hb]
    | succ i =>
      have hi' : i < σ.length := by simpa using hi
      have hstep : ExpArith.seqAt 1 (b + 2 * binCodeList σ) (i + 1) =
          ExpArith.seqAt 1 (binCodeList σ) i := by
        rw [ExpArith.seqAt_def, ExpArith.seqAt_def, one_mul, one_mul,
          (by rfl : ExpArith.exp2 (i + 1) = 2 ^ (i + 1)),
          (by rfl : ExpArith.exp2 i = 2 ^ i), ExpArith.exp2_one,
          ExpArith.divM_nat (Nat.two_pow_pos _), ExpArith.divM_nat (Nat.two_pow_pos _),
          ExpArith.modM_nat (by decide), ExpArith.modM_nat (by decide), pow_succ',
          ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt hb, zero_add]
      simpa [binCodeList] using hstep.trans (ih hσ' hi')

private theorem computableIn_of_eq {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : ComputableIn O f) (h : ∀ x, f x = g x) : ComputableIn O g :=
  (funext h : f = g) ▸ hf

private theorem primrec_binCodeList : Primrec binCodeList :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun σ ↦ by
    induction σ with | nil => rfl | cons b l ih => simpa [binCodeList] using ih

private theorem primrec_all_lt_two :
    Primrec (fun l : List ℕ ↦ l.all (fun x ↦ decide (x < 2))) := by
  have hfold : Primrec (fun l : List ℕ ↦ l.foldl (fun acc x ↦ acc && decide (x < 2)) true) :=
    Primrec.list_foldl Primrec.id (Primrec.const true)
      (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
        ((PrimrecPred.decide Primrec.nat_lt).comp
          (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.const 2)))).to₂
  refine hfold.of_eq fun l ↦ ?_
  suffices ∀ (b : Bool) (l : List ℕ),
      l.foldl (fun acc x ↦ acc && decide (x < 2)) b = (b && l.all (fun x ↦ decide (x < 2))) from
    (this true l).trans (Bool.true_and _)
  intro b l; induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    simpa only [List.foldl_cons, List.all_cons, Bool.and_assoc] using ih (b && decide (a < 2))

private theorem henkin_modelsWKL0_of_modelsWKL0_nat {𝒮 : Set (Set ℕ)} (hIdeal : IsTuringIdeal 𝒮)
    (hW : ∀ T : Set ℕ, IsInfPrefixClosedTreeM ℕ 𝒮 2 1 T →
      ∃ f : ℕ → ℕ, IsCodedFunction 𝒮 f ∧ (∀ x : ℕ, f x < 2) ∧
        ∀ n : ℕ, ∃ c < 2 ^ n, (∀ i < n, ExpArith.seqAt 1 c i = f i) ∧ ExpArith.mPair n c ∈ T) :
    ∀ T' ∈ {f : ℕ → ℕ | IsCodedFunction 𝒮 f},
      IsCodedBinaryTree T' → IsInfiniteCodedTree T' →
      ∃ f ∈ {f : ℕ → ℕ | IsCodedFunction 𝒮 f}, IsBinaryBranch T' f := by
  classical
  have hI0 : ModelsISigma 0 ℕ 𝒮 := modelsISigma_nat 0 𝒮
  have hprim_toList : Primrec₂ (fun n c : ℕ ↦ List.ofFn (fun i : Fin n ↦ ExpArith.seqAt 1 c i)) :=
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
      (primrec_seqAt1_nat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂.of_eq fun n c ↦
      List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
  intro T' hT' hbin hinf; rw [Set.mem_ofPred_eq] at hT'
  obtain ⟨X, hX, hT'_comp⟩ := hIdeal.isCodedFunction_iff_exists_computableIn.mp hT'
  let T : Set ℕ := {p : ℕ | IsCodedSeqM (2 : ℕ) 1 p ∧
    T' (encodeSeq (List.ofFn (fun i : Fin (ExpArith.mUnpair1 p) ↦
      ExpArith.seqAt 1 (ExpArith.mUnpair2 p) i))) = 1}
  have hT_mem : T ∈ 𝒮 := by
    have hcomp_list : Computable (fun p : ℕ ↦ encodeSeq (List.ofFn
        (fun i : Fin (ExpArith.mUnpair1 p) ↦ ExpArith.seqAt 1 (ExpArith.mUnpair2 p) i))) :=
      (Primrec.encode.to_comp.comp (hprim_toList.to_comp.comp
        (Computable.fst.comp computable_mUnpair_nat)
        (Computable.snd.comp computable_mUnpair_nat))).of_eq fun p ↦ by rw [encodeSeq_eq_encode]
    have hcomp_lt : Computable (fun p : ℕ ↦ decide (ExpArith.mUnpair2 p <
        2 ^ ExpArith.mUnpair1 p)) :=
      (PrimrecPred.decide Primrec.nat_lt).to_comp.comp
        ((Computable.snd.comp computable_mUnpair_nat).pair
          (primrec_two_pow'.to_comp.comp (Computable.fst.comp computable_mUnpair_nat)))
    have hind := ComputableIn.comp
      (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn
      (ComputableIn.comp Primrec.and.computableIn (ComputableIn.pair hcomp_lt.computableIn
        (ComputableIn.comp Primrec.beq.computableIn (ComputableIn.pair
          (ComputableIn.comp hT'_comp hcomp_list.computableIn) (ComputableIn.const 1)))))
    have hT_pred : ComputableIn {X.oracle} (fun p : ℕ ↦ T.indicator (1 : ℕ → ℕ) p) :=
      computableIn_of_eq hind fun p ↦ by
        have hT_iff : p ∈ T ↔ ExpArith.mUnpair2 p < 2 ^ ExpArith.mUnpair1 p ∧
            T' (encodeSeq (List.ofFn (fun i : Fin (ExpArith.mUnpair1 p) ↦
              ExpArith.seqAt 1 (ExpArith.mUnpair2 p) i))) = 1 := by
          simp only [T, Set.mem_ofPred_eq, isCodedSeqM_iff, one_mul]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun i _ ↦ by
            rw [← ExpArith.exp2_one (M := ℕ)]; exact ExpArith.seqAt_lt hI0 1 _ i⟩, h2⟩⟩
        by_cases hp : p ∈ T
        · have h1 := hT_iff.mp hp
          simp only [hp, Set.indicator_of_mem, Pi.one_apply, id_eq, h1.1, decide_true, h1.2,
            beq_self_eq_true, Bool.and_self, Bool.cond_true]
        · have h1 : ¬ (ExpArith.mUnpair2 p < 2 ^ ExpArith.mUnpair1 p ∧
              T' (encodeSeq (List.ofFn (fun i : Fin (ExpArith.mUnpair1 p) ↦
                ExpArith.seqAt 1 (ExpArith.mUnpair2 p) i))) = 1) := mt hT_iff.mpr hp
          simp only [hp, Set.indicator_of_notMem, not_false_eq_true, id_eq, Bool.cond_eq_ite,
            ite_eq_right_iff, one_ne_zero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact h1
    exact hIdeal.mem_of_turingReducible hX
      ((Set.turingReducible_iff_computableIn_indicator T X.oracle).2 hT_pred)
  have hT_tree : IsInfPrefixClosedTreeM ℕ 𝒮 2 1 T := by
    refine ⟨hT_mem, fun _ hp ↦ hp.1, fun p₁ p₂ hp₁ hp₂ hpref ↦ ⟨hp₁, ?_⟩, fun n ↦ ?_⟩
    · rw [isSeqPrefixM_iff] at hpref
      refine (hbin _ hp₂.2).2 _ (List.prefix_iff_eq_take.mpr ?_)
      exact List.ext_getElem (by simp [hpref.1]) fun i h1 h2' ↦ by
        simp only [List.getElem_ofFn, List.getElem_take]; exact hpref.2 i (by simpa using h1)
    · obtain ⟨σ, hlen, hσ⟩ := hinf n
      have hσ_lt : ∀ x ∈ σ, x < 2 := fun x hx ↦ Nat.lt_succ_of_le ((hbin σ hσ).1 x hx)
      refine ⟨ExpArith.mPair n (binCodeList σ), ⟨ExpArith.isCodedSeqM_mPair_binary hI0
          (hlen ▸ binCodeList_lt hσ_lt), ?_⟩, by rw [ExpArith.mUnpair1_mPair hI0]⟩
      rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
      have heq_list : List.ofFn (fun i : Fin n ↦ ExpArith.seqAt 1 (binCodeList σ) i) = σ :=
        List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ by
          simp only [List.getElem_ofFn, seqAt_binCodeList hσ_lt hi2,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
      rwa [heq_list]
  obtain ⟨f, hf, hlt, hbr⟩ := hW T hT_tree
  refine ⟨f, hf, fun n ↦ Nat.le_of_lt_succ (hlt n), fun n ↦ ?_⟩
  obtain ⟨c, _, hseq, hmem⟩ := hbr n
  have h2 := hmem.2; rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at h2
  have heq_list : List.ofFn (fun i : Fin n ↦ ExpArith.seqAt 1 c i) =
      List.ofFn (fun i : Fin n ↦ f i) :=
    List.ext_getElem (by simp) fun i hi1 _ ↦ by
      simp only [List.getElem_ofFn]; exact hseq i (by simpa using hi1)
  rwa [heq_list, encodeSeq_ofFn_eq_encodeNatPrefix] at h2

private theorem modelsWKL0_nat_of_henkin_modelsWKL0 {𝒮 : Set (Set ℕ)} (hIdeal : IsTuringIdeal 𝒮)
    (hW : ∀ T' ∈ {f : ℕ → ℕ | IsCodedFunction 𝒮 f},
      IsCodedBinaryTree T' → IsInfiniteCodedTree T' →
      ∃ f ∈ {f : ℕ → ℕ | IsCodedFunction 𝒮 f}, IsBinaryBranch T' f) :
    ∀ T : Set ℕ, IsInfPrefixClosedTreeM ℕ 𝒮 2 1 T →
      ∃ f : ℕ → ℕ, IsCodedFunction 𝒮 f ∧ (∀ x : ℕ, f x < 2) ∧
        ∀ n : ℕ, ∃ c < 2 ^ n, (∀ i < n, ExpArith.seqAt 1 c i = f i) ∧ ExpArith.mPair n c ∈ T := by
  classical
  have hI0 : ModelsISigma 0 ℕ 𝒮 := modelsISigma_nat 0 𝒮
  intro T hT
  let T' : ℕ → ℕ := fun s ↦
    if (decodeSeq s).all (fun x ↦ decide (x < 2)) ∧
        ExpArith.mPair (decodeSeq s).length (binCodeList (decodeSeq s)) ∈ T then 1 else 0
  have hT'_mem : T' ∈ {f : ℕ → ℕ | IsCodedFunction 𝒮 f} := by
    rw [Set.mem_ofPred_eq]
    have hprim_mp_dec : Primrec (fun s : ℕ ↦
        ExpArith.mPair (decodeSeq s).length (binCodeList (decodeSeq s))) :=
      (primrec_mPair_nat.comp (Primrec.list_length.comp (Primrec.ofNat (List ℕ)))
        (primrec_binCodeList.comp (Primrec.ofNat (List ℕ)))).of_eq fun s ↦ by
          rw [← decodeSeq_eq_ofNat s]
    have hdec_comp : Primrec (fun s : ℕ ↦ (decodeSeq s).all (fun x ↦ decide (x < 2))) :=
      (primrec_all_lt_two.comp (Primrec.ofNat (List ℕ))).of_eq fun s ↦ by
        rw [← decodeSeq_eq_ofNat s]
    have hcomp_in := ComputableIn.comp (Set.computableIn_indicator T) hprim_mp_dec.computableIn
    have hraw := ComputableIn.comp
      (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn
      (ComputableIn.comp Primrec.and.computableIn (ComputableIn.pair hdec_comp.computableIn
        (ComputableIn.comp Primrec.beq.computableIn
          (ComputableIn.pair hcomp_in (ComputableIn.const 1)))))
    exact hIdeal.isCodedFunction_of_computableIn hT.1 (computableIn_of_eq hraw fun s ↦ by
      dsimp only [T']
      by_cases h1 : (decodeSeq s).all (fun x ↦ decide (x < 2)) = true <;>
        by_cases h2 : ExpArith.mPair (decodeSeq s).length (binCodeList (decodeSeq s)) ∈ T
      · simp only [h1, h2, Set.indicator_of_mem, Pi.one_apply, id_eq, beq_self_eq_true,
          Bool.and_self, Bool.cond_true, and_self, ↓reduceIte]
      · simp only [h1, h2, Set.indicator_of_notMem, not_false_eq_true, id_eq, Bool.cond_eq_ite,
          Bool.and_eq_true, beq_iff_eq, zero_ne_one, and_false, ↓reduceIte]
      · simp only [Bool.not_eq_true] at h1
        simp only [h1, h2, Set.indicator_of_mem, Pi.one_apply, id_eq, Bool.false_and,
          Bool.cond_false, Bool.false_eq_true, false_and, ↓reduceIte]
      · simp only [Bool.not_eq_true] at h1
        simp only [h1, h2, Set.indicator_of_notMem, not_false_eq_true, id_eq, Bool.false_and,
          Bool.cond_false, Bool.false_eq_true, false_and, ↓reduceIte])
  have hbin : IsCodedBinaryTree T' := by
    intro σ hσ; dsimp only [T'] at hσ; rw [decodeSeq_encodeSeq] at hσ
    split_ifs at hσ with hc
    have hσ_lt : ∀ x ∈ σ, x < 2 := by simpa [List.all_eq_true] using hc.1
    refine ⟨fun x hx ↦ Nat.lt_succ_iff.mp (hσ_lt x hx), fun τ hτσ ↦ ?_⟩
    have hτ_lt : ∀ x ∈ τ, x < 2 := fun x hx ↦ hσ_lt x (hτσ.subset hx)
    have hτ_pref : IsSeqPrefixM 1 (ExpArith.mPair τ.length (binCodeList τ))
        (ExpArith.mPair σ.length (binCodeList σ)) := by
      rw [isSeqPrefixM_iff, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair1_mPair hI0,
        ExpArith.mUnpair2_mPair hI0, ExpArith.mUnpair2_mPair hI0]
      refine ⟨hτσ.length_le, fun i hi ↦ ?_⟩
      rw [seqAt_binCodeList hτ_lt hi, seqAt_binCodeList hσ_lt (lt_of_lt_of_le hi hτσ.length_le)]
      obtain ⟨w, hw⟩ := hτσ; subst hw; exact (List.getD_append τ w 0 i hi).symm
    have hτ_mem := hT.2.2.1 _ _ (ExpArith.isCodedSeqM_mPair_binary hI0 (binCodeList_lt hτ_lt))
      hc.2 hτ_pref
    dsimp only [T']; rw [decodeSeq_encodeSeq]
    exact ite_eq_left ⟨by simpa [List.all_eq_true] using hτ_lt, hτ_mem⟩
  have hinf : IsInfiniteCodedTree T' := by
    intro n; obtain ⟨p, hpT, hnp⟩ := hT.2.2.2 n
    have hpref := ExpArith.isSeqPrefixM_mPair_seqPrefix hI0 (n := n) (p := p) hnp
    let c := ExpArith.seqPrefix 1 (ExpArith.mUnpair2 p) n
    have hc : c < ExpArith.exp2 n := by
      simpa only [one_mul] using ExpArith.seqPrefix_lt hI0 (1 : ℕ) (ExpArith.mUnpair2 p) n
    let σ : List ℕ := List.ofFn (fun i : Fin n ↦ ExpArith.seqAt 1 c i)
    have hσ_lt : ∀ x ∈ σ, x < 2 := by
      intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
      rw [← ExpArith.exp2_one (M := ℕ)]; exact ExpArith.seqAt_lt hI0 1 c i.val
    have hbin_eq : binCodeList σ = c :=
      ExpArith.seqAt_ext hI0 (K := 1) (n := n)
        (show binCodeList σ < ExpArith.exp2 (1 * n) by
          have h' : binCodeList σ < 2 ^ σ.length := binCodeList_lt hσ_lt
          rw [one_mul]; change binCodeList σ < 2 ^ n
          simpa only [σ, List.length_ofFn] using h')
        (show c < ExpArith.exp2 (1 * n) by simpa only [one_mul] using hc) fun i hi ↦ by
          rw [seqAt_binCodeList hσ_lt (by simpa [σ] using hi)]
          simp [σ, List.getD_eq_getElem?_getD, hi]
    have hmem_c := hT.2.2.1 _ p hpref.1 hpT hpref.2
    refine ⟨σ, by simp [σ], ?_⟩
    dsimp only [T']; rw [decodeSeq_encodeSeq]
    exact ite_eq_left ⟨by simpa [List.all_eq_true] using hσ_lt, by simpa [σ, hbin_eq] using hmem_c⟩
  obtain ⟨f, hf, hle1, hbr⟩ := hW T' hT'_mem hbin hinf
  refine ⟨f, hf, fun x ↦ Nat.lt_succ_of_le (hle1 x), fun n ↦ ?_⟩
  have hTn := hbr n; dsimp only [T'] at hTn
  rw [← encodeSeq_ofFn_eq_encodeNatPrefix, decodeSeq_encodeSeq] at hTn
  split_ifs at hTn with hc
  let σ := List.ofFn (fun i : Fin n ↦ f i)
  have hσ_lt : ∀ x ∈ σ, x < 2 := by simpa [σ, List.all_eq_true] using hc.1
  refine ⟨binCodeList σ, (by simpa [σ] using binCodeList_lt hσ_lt), fun i hi ↦ ?_, ?_⟩
  · rw [seqAt_binCodeList hσ_lt (by simpa [σ] using hi)]
    simp [σ, List.getD_eq_getElem?_getD, hi]
  · simpa [σ] using hc.2

/-- Bridge between second-order $\mathsf{WKL}_0$ on $\mathbb{N}$ (`ModelsWKL0 ℕ 𝒮`) and
higher-order Henkin $\mathsf{WKL}_0$ (`HenkinHierarchy.ModelsWKL0`) for any `HenkinHierarchy`
whose sequence carrier consists of the $\mathcal{S}$-coded functions. -/
theorem modelsWKL0_nat_iff_henkin {𝒮 : Set (Set ℕ)} {H : HenkinHierarchy}
    (hseqs : H.seqs = {f : ℕ → ℕ | IsCodedFunction 𝒮 f}) :
    ModelsWKL0 ℕ 𝒮 ↔ IsTuringIdeal 𝒮 ∧ H.ModelsWKL0 := by
  rw [modelsWKL0_nat_iff_isInfPrefixClosedTreeM, HenkinHierarchy.modelsWKL0_iff, hseqs]
  exact and_congr_right fun hIdeal ↦
    ⟨henkin_modelsWKL0_of_modelsWKL0_nat hIdeal, modelsWKL0_nat_of_henkin_modelsWKL0 hIdeal⟩

/-- Positive witness: $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ satisfies $\mathsf{WKL}_0$. -/
theorem modelsWKL0_nat_univ : ModelsWKL0 ℕ Set.univ := modelsACA0_nat_univ.modelsWKL0

/-- Negative witness: $(\mathbb{N}, \emptyset)$ refutes $\mathsf{WKL}_0$. -/
theorem not_modelsWKL0_nat_empty : ¬ ModelsWKL0 ℕ ∅ := fun h ↦ not_modelsRCA0_nat_empty h.1

/-- Positive witness: $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ satisfies
$\Sigma^0_1$-separation. -/
theorem modelsSigma1Sep_nat_univ : ModelsSigma1Sep ℕ Set.univ := modelsWKL0_nat_univ.modelsSigma1Sep

/-- Negative witness: $(\mathbb{N}, \emptyset)$ refutes $\Sigma^0_1$-separation. -/
theorem not_modelsSigma1Sep_nat_empty : ¬ ModelsSigma1Sep ℕ ∅ := fun h ↦ by
  obtain ⟨_, hmem, _⟩ := h (m := 0) (k := 0) .falsum .falsum (.of_isSigma0 .falsum)
    (.of_isSigma0 .falsum) Fin.elim0 Fin.elim0 (fun j ↦ Fin.elim0 j) (fun _ h' ↦ h'.1)
  exact hmem

private theorem rePred_exists_code_evaln {p : ℕ → Prop} (hp : REPred p) :
    ∃ c : Nat.Partrec.Code,
      ∀ x : ℕ, p x ↔ ∃ k : ℕ, (Nat.Partrec.Code.evaln k c x).isSome = true := by
  obtain ⟨c, hc⟩ :=
    Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 (hp.map (Computable.const 0).to₂))
  refine ⟨c, fun x ↦ ?_⟩
  have hdom : p x ↔ (c.eval x).Dom := by
    have hx := congrFun hc x
    simp only [Part.ext_iff, Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff,
      exists_prop, and_true, exists_const] at hx
    rw [Part.dom_iff_mem]
    exact ⟨fun h ↦ ⟨0, (hx 0).mpr ⟨h, rfl⟩⟩, fun ⟨y, hy⟩ ↦ ((hx y).mp hy).1⟩
  rw [hdom, Part.dom_iff_mem]
  exact ⟨fun ⟨y, hy⟩ ↦ let ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      ⟨k, Option.isSome_iff_exists.mpr ⟨y, hk⟩⟩,
    fun ⟨k, hk⟩ ↦ let ⟨y, hy⟩ := Option.isSome_iff_exists.mp hk
      ⟨y, Nat.Partrec.Code.evaln_sound hy⟩⟩

private theorem computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} (hp : ComputablePred p) {f : α → β} (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical exact (hp.decide.comp hf).computablePred

private theorem computablePred_sepTree (cA cB : Nat.Partrec.Code) :
    ComputablePred (fun p : ℕ ↦ IsCodedSeqM (2 : ℕ) 1 p ∧ ∀ i < ExpArith.mUnpair1 p,
      ((∃ k < ExpArith.mUnpair1 p, (Nat.Partrec.Code.evaln k cA i).isSome = true) →
        ExpArith.seqAt 1 (ExpArith.mUnpair2 p) i = 1) ∧
      ((∃ k < ExpArith.mUnpair1 p, (Nat.Partrec.Code.evaln k cB i).isSome = true) →
        ExpArith.seqAt 1 (ExpArith.mUnpair2 p) i = 0)) := by
  have hI0 : ModelsISigma 0 ℕ computableOmegaModel := modelsISigma_nat 0 _
  have hcomp_evaln (c : Nat.Partrec.Code) : ComputablePred (fun q : (ℕ × ℕ) × ℕ ↦
      (Nat.Partrec.Code.evaln q.2 c q.1.2).isSome = true) :=
    (Primrec.eq.comp (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.const c)).pair (Primrec.snd.comp Primrec.fst))))
      (Primrec.const true)).computablePred
  have hcomp_ex (c : Nat.Partrec.Code) : ComputablePred (fun q : ℕ × ℕ ↦
      ∃ k < ExpArith.mUnpair1 q.1, (Nat.Partrec.Code.evaln k c q.2).isSome = true) :=
    computablePred_comp (ComputablePred.exists_lt
        (p := fun (q : ℕ × ℕ) (k : ℕ) ↦ (Nat.Partrec.Code.evaln k c q.2).isSome = true)
        (hcomp_evaln c))
      (Computable.id.pair (Computable.fst.comp computable_mUnpair_nat |>.comp Computable.fst))
  have hcomp_seqAt (v : ℕ) : ComputablePred (fun q : ℕ × ℕ ↦
      ExpArith.seqAt 1 (ExpArith.mUnpair2 q.1) q.2 = v) :=
    computablePred_comp (Primrec.eq.comp primrec_seqAt1_nat (Primrec.const v)).computablePred
      ((Computable.snd.comp computable_mUnpair_nat |>.comp Computable.fst).pair Computable.snd)
  have hcomp_imp (c : Nat.Partrec.Code) (v : ℕ) : ComputablePred (fun q : ℕ × ℕ ↦
      (∃ k < ExpArith.mUnpair1 q.1, (Nat.Partrec.Code.evaln k c q.2).isSome = true) →
        ExpArith.seqAt 1 (ExpArith.mUnpair2 q.1) q.2 = v) :=
    ((hcomp_ex c).and (hcomp_seqAt v).not).not.of_eq fun _ ↦
      by simp only [not_and, not_not, imp_iff_not_or, Classical.not_not]
  have hcomp_body := (hcomp_imp cA 1).and (hcomp_imp cB 0)
  have hcomp_all : ComputablePred (fun p : ℕ ↦ ∀ i < ExpArith.mUnpair1 p,
      ((∃ k < ExpArith.mUnpair1 p, (Nat.Partrec.Code.evaln k cA i).isSome = true) →
        ExpArith.seqAt 1 (ExpArith.mUnpair2 p) i = 1) ∧
      ((∃ k < ExpArith.mUnpair1 p, (Nat.Partrec.Code.evaln k cB i).isSome = true) →
        ExpArith.seqAt 1 (ExpArith.mUnpair2 p) i = 0)) :=
    (computablePred_comp (ComputablePred.exists_lt
        (p := fun p i ↦ ¬ (((∃ k < ExpArith.mUnpair1 p,
          (Nat.Partrec.Code.evaln k cA i).isSome = true) →
            ExpArith.seqAt 1 (ExpArith.mUnpair2 p) i = 1) ∧
          ((∃ k < ExpArith.mUnpair1 p, (Nat.Partrec.Code.evaln k cB i).isSome = true) →
            ExpArith.seqAt 1 (ExpArith.mUnpair2 p) i = 0))) hcomp_body.not).not
      (Computable.id.pair (Computable.fst.comp computable_mUnpair_nat))).of_eq fun p ↦ by
        dsimp only; push Not; rfl
  have hcomp_seq : ComputablePred (fun p : ℕ ↦ IsCodedSeqM (2 : ℕ) 1 p) :=
    (computablePred_comp Primrec.nat_lt.computablePred
      ((Computable.snd.comp computable_mUnpair_nat).pair
        (primrec_two_pow'.to_comp.comp (Computable.fst.comp computable_mUnpair_nat)))).of_eq
      fun p ↦ by
        simp only [isCodedSeqM_iff, one_mul]
        exact ⟨fun h ↦ ⟨h, fun i _ ↦ by
          rw [← ExpArith.exp2_one (M := ℕ)]; exact ExpArith.seqAt_lt hI0 1 _ i⟩, fun h ↦ h.1⟩
  exact hcomp_seq.and hcomp_all

/-- Negative witness: the computable $\omega$-model $\mathsf{REC}$ (`computableOmegaModel`)
refutes $\mathsf{WKL}_0$ (`¬ ModelsWKL0 ℕ computableOmegaModel`). -/
theorem not_modelsWKL0_computableOmegaModel : ¬ ModelsWKL0 ℕ computableOmegaModel := by
  classical
  intro hWKL
  obtain ⟨A, B, hA, hB, hInsep⟩ := TauCeti.exists_computablyInseparable_rePred
  obtain ⟨cA, hcA⟩ := rePred_exists_code_evaln hA
  obtain ⟨cB, hcB⟩ := rePred_exists_code_evaln hB
  let T : Set ℕ := {p : ℕ | IsCodedSeqM (2 : ℕ) 1 p ∧
    ∀ i < ExpArith.mUnpair1 p,
      ((∃ k < ExpArith.mUnpair1 p, (Nat.Partrec.Code.evaln k cA i).isSome = true) →
        ExpArith.seqAt 1 (ExpArith.mUnpair2 p) i = 1) ∧
      ((∃ k < ExpArith.mUnpair1 p, (Nat.Partrec.Code.evaln k cB i).isSome = true) →
        ExpArith.seqAt 1 (ExpArith.mUnpair2 p) i = 0)}
  have hI0 : ModelsISigma 0 ℕ computableOmegaModel := hWKL.1.1.1
  have hT : IsInfPrefixClosedTreeM ℕ computableOmegaModel 2 1 T := by
    refine ⟨mem_computableOmegaModel_iff.mpr (computablePred_sepTree cA cB),
      fun _ hp ↦ hp.1, fun p₁ p₂ hp₁ hp₂ hpref ↦ ⟨hp₁, fun i hi ↦ ?_⟩, fun n ↦ ?_⟩
    · rw [isSeqPrefixM_iff] at hpref
      have hi₂ : i < ExpArith.mUnpair1 p₂ := lt_of_lt_of_le hi hpref.1
      rw [hpref.2 i hi]
      exact ⟨fun ⟨k, hk, hkA⟩ ↦ (hp₂.2 i hi₂).1 ⟨k, lt_of_lt_of_le hk hpref.1, hkA⟩,
        fun ⟨k, hk, hkB⟩ ↦ (hp₂.2 i hi₂).2 ⟨k, lt_of_lt_of_le hk hpref.1, hkB⟩⟩
    · let σ : List ℕ := (List.range n).map fun i ↦
        if ∃ k < n, (Nat.Partrec.Code.evaln k cA i).isSome = true then 1 else 0
      have hσ_lt : ∀ x ∈ σ, x < 2 := by
        intro x hx; simp only [σ, List.mem_map, List.mem_range] at hx
        obtain ⟨_, _, rfl⟩ := hx; split_ifs <;> omega
      let c := binCodeList σ
      have hc : c < 2 ^ n := by
        have h' : c < 2 ^ σ.length := binCodeList_lt hσ_lt
        simpa only [σ, List.length_map, List.length_range] using h'
      refine ⟨ExpArith.mPair n c, ⟨ExpArith.isCodedSeqM_mPair_binary hI0 hc, fun i hi ↦ ?_⟩,
        by rw [ExpArith.mUnpair1_mPair hI0]⟩
      rw [ExpArith.mUnpair1_mPair hI0] at hi
      rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0,
        seqAt_binCodeList hσ_lt (by simpa only [σ, List.length_map, List.length_range] using hi)]
      have hget : σ.getD i 0 =
          if ∃ k < n, (Nat.Partrec.Code.evaln k cA i).isSome = true then 1 else 0 := by
        simp only [σ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
          Option.map_some, Option.getD_some]
      rw [hget]
      refine ⟨fun h1 ↦ ite_eq_left h1, fun ⟨k, _, hkB⟩ ↦ ?_⟩
      have hnotA : ¬ ∃ k < n, (Nat.Partrec.Code.evaln k cA i).isSome = true := by
        rintro ⟨k', _, hkA⟩
        exact Set.disjoint_left.1 hInsep.disjoint ((hcA i).mpr ⟨k', hkA⟩) ((hcB i).mpr ⟨k, hkB⟩)
      exact ite_eq_right hnotA
  obtain ⟨f, hf_coded, _, hbranch⟩ := hWKL.2 T hT
  have hf_comp : Computable f := isCodedFunction_computableOmegaModel_iff.mp
    ((isCodedFun_nat_iff_isCodedFunction isTuringIdeal_computableOmegaModel).mp hf_coded)
  let C : Set ℕ := {x : ℕ | f x = 1}
  have hC_comp : ComputablePred (· ∈ C) :=
    ((PrimrecPred.decide Primrec.eq).to_comp.comp
      (hf_comp.pair (Computable.const 1))).computablePred
  obtain ⟨x, hxC, hxB⟩ := hInsep.inter_nonempty C hC_comp fun x hxA ↦ by
    obtain ⟨k, hk⟩ := (hcA x).mp hxA
    obtain ⟨c, _, hcf, hmc⟩ := hbranch (x + k + 1)
    have h1 := (hmc.2 x (by rw [ExpArith.mUnpair1_mPair hI0]; omega)).1
      ⟨k, by rw [ExpArith.mUnpair1_mPair hI0]; omega, hk⟩
    rw [ExpArith.mUnpair2_mPair hI0, hcf x (by omega)] at h1; exact h1
  obtain ⟨k, hk⟩ := (hcB x).mp hxB
  obtain ⟨c, _, hcf, hmc⟩ := hbranch (x + k + 1)
  have h0 := (hmc.2 x (by rw [ExpArith.mUnpair1_mPair hI0]; omega)).2
    ⟨k, by rw [ExpArith.mUnpair1_mPair hI0]; omega, hk⟩
  rw [ExpArith.mUnpair2_mPair hI0, hcf x (by omega)] at h0
  exact absurd (hxC.symm.trans h0) one_ne_zero

/-- Negative witness: the computable $\omega$-model $\mathsf{REC}$ (`computableOmegaModel`)
refutes $\Sigma^0_1$-separation (`¬ ModelsSigma1Sep ℕ computableOmegaModel`). -/
theorem not_modelsSigma1Sep_computableOmegaModel :
    ¬ ModelsSigma1Sep ℕ computableOmegaModel :=
  fun h ↦ not_modelsWKL0_computableOmegaModel (h.modelsWKL0 modelsRCA0_nat_computableOmegaModel)

end OmegaModelsAndWitnesses
