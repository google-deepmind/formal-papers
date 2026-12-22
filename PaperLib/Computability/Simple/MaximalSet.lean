module

public import PaperLib.Computability.Simple.DenseSimple

import PaperLib.Computability.Simple.EffectiveSimple
import TauCeti.Computability.Primrec.FiniteSet

/-!
# Maximal Sets, Relativized $A$-Maximal Sets, and Martin's Dense Simplicity Theorem

This module develops c.e. maximal sets, oracle-relativized $A$-maximal sets, and Martin's Dense
Simplicity Theorem (1963), proved under standard Lean axioms:

1. **Maximal sets and $A$-maximal sets**: Defines `Set.IsMaximalIn` and `Set.IsCEMaximal`,
   establishes empty-oracle and program-code characterizations (`Set.isMaximalIn_empty_iff`,
   `Set.isMaximalIn_iff_forall_code`, `Set.isCEMaximal_iff_forall_code`), proves invariance under
   Turing-equivalent oracles and finite symmetric differences (`Set.isMaximalIn_congr_oracle`,
   `Set.isMaximalIn_congr_symmDiff_finite`, `Set.isCEMaximal_congr_symmDiff_finite`), and shows
   that complements of $A$-maximal sets contain no infinite $A$-c.e. subsets
   (`Set.IsMaximalIn.finite_of_rePredIn_subset_compl`, `Set.IsMaximalIn.not_computablePredIn`,
   `Set.IsMaximalIn.not_turingReducible`, `Set.IsCEMaximal.simple`).
2. **Martin's Dense Simplicity Theorem (1963)**: Proves that every $A$-maximal set is $A$-dense
   simple (`Set.IsMaximalIn.isDenseSimpleIn`), deduces that every maximal c.e. set is dense simple
   and hypersimple (`Set.IsCEMaximal.isDenseSimple`, `Set.IsCEMaximal.hypersimple`), and refutes
   maximality of Post's simple set (`Set.not_isCEMaximal_postSimpleSet`).

## Main declarations

- `Set.IsMaximalIn`, `Set.IsCEMaximal`, `Set.isMaximalIn_iff_forall_code`,
  `Set.isCEMaximal_iff_forall_code`, `Set.isMaximalIn_congr_oracle`,
  `Set.isMaximalIn_congr_symmDiff_finite`, `Set.isCEMaximal_congr_symmDiff_finite`,
  `Set.IsMaximalIn.finite_of_rePredIn_subset_compl`, `Set.IsCEMaximal.simple`.
- `Set.IsMaximalIn.isDenseSimpleIn`, `Set.IsCEMaximal.isDenseSimple`,
  `Set.IsCEMaximal.hypersimple`, `Set.not_isCEMaximal_postSimpleSet`.
-/

public section

open scoped Computability
open Encodable Denumerable Filter Function PaperLib.Computability

section OracleHelpers

private lemma computableIn_find_bool {G : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α]
    {b : α × ℕ → Bool} (hb : ComputableIn G b) (hex : ∀ a, ∃ n, b (a, n) = true) :
    ComputableIn G (fun a ↦ Nat.find (hex a)) := by
  classical
  have hnot : ComputableIn G (fun p : α × ℕ ↦ !b p) := Primrec.not.computableIn.comp hb
  refine (Nat.RecursiveIn.rfind hnot).of_eq fun m ↦ ?_
  cases e : decode (α := α) m with
  | none => simpa [e, decode_prod_val] using Nat.rfind_zero_none (fun _ ↦ Part.none) rfl
  | some a =>
    simp only [decode_prod_val, Nat.unpair_pair, decode_nat, Option.map_some, e,
      Option.bind_some, Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some, encode_nat]
    have hrfind : (Nat.rfind fun n ↦ Part.some (decide (encode (!b (a, n)) = 0))) =
        Nat.rfind fun n ↦ Part.some (b (a, n)) := by
      congr 1; funext n; cases b (a, n) <;> rfl
    rw [hrfind, Part.eq_some_iff]
    exact Nat.mem_rfind.2 ⟨by simp [Nat.find_spec (hex a)],
      fun hn ↦ by simp [Bool.eq_false_iff.2 (Nat.find_min (hex a) hn)]⟩

private lemma rePredIn_mono_oracle {α : Type*} [Primcodable α] {O₁ O₂ : ℕ →. ℕ} {p : α → Prop}
    (hO : O₁ ≤ᵀ O₂) (hp : REPredIn {O₁} p) : REPredIn {O₂} p :=
  rePredIn_iff.mpr <| (rePredIn_iff.mp hp).subst fun g hg ↦ by
    rw [Set.mem_singleton_iff.mp hg]; exact hO

private lemma rePredIn_empty_oracle_iff {α : Type*} [Primcodable α] {p : α → Prop} :
    REPredIn {(∅ : Set ℕ).oracle} p ↔ REPred p := by
  refine ⟨fun hp ↦ ?_, PaperLib.Computability.REPred.rePredIn⟩
  have h := rePredIn_iff.mp hp; rw [Set.oracle_empty] at h; exact h.partrec_of_const

private lemma rePredIn_setOracle_or {α : Type*} [Primcodable α] {A : Set ℕ} {p q : α → Prop}
    (hp : REPredIn {A.oracle} p) (hq : REPredIn {A.oracle} q) :
    REPredIn {A.oracle} (fun a ↦ p a ∨ q a) := by
  have hA : A.oracle = ((A.indicator (1 : ℕ → ℕ) : ℕ → ℕ) : ℕ →. ℕ) :=
    funext fun n ↦ A.oracle_apply n
  rw [hA] at hp hq ⊢; exact hp.or hq

end OracleHelpers

namespace Set

/-! ### Maximal Sets and Relativized $A$-Maximal Sets -/

/-- A set `M : Set ℕ` is **$A$-maximal** (`M.IsMaximalIn A`) if `M` is $A$-c.e., `Mᶜ` is infinite,
and every $A$-c.e. superset `W ⊇ M` satisfies `(W \ M).Finite` or `Wᶜ.Finite`. -/
def IsMaximalIn (M A : Set ℕ) : Prop :=
  REPredIn {A.oracle} (· ∈ M) ∧ Mᶜ.Infinite ∧
    ∀ W : Set ℕ, REPredIn {A.oracle} (· ∈ W) → M ⊆ W → (W \ M).Finite ∨ Wᶜ.Finite

/-- Definitional unfolding of `Set.IsMaximalIn`. -/
theorem isMaximalIn_def (M A : Set ℕ) :
    M.IsMaximalIn A = (REPredIn {A.oracle} (· ∈ M) ∧ Mᶜ.Infinite ∧
      ∀ W : Set ℕ, REPredIn {A.oracle} (· ∈ W) → M ⊆ W → (W \ M).Finite ∨ Wᶜ.Finite) := by rfl

/-- Equivalence characterization of `Set.IsMaximalIn`. -/
@[grind =] theorem isMaximalIn_iff {M A : Set ℕ} :
    M.IsMaximalIn A ↔ REPredIn {A.oracle} (· ∈ M) ∧ Mᶜ.Infinite ∧
      ∀ W : Set ℕ, REPredIn {A.oracle} (· ∈ W) → M ⊆ W → (W \ M).Finite ∨ Wᶜ.Finite := Iff.rfl

/-- An $A$-maximal set is $A$-c.e. -/
theorem IsMaximalIn.rePredIn {M A : Set ℕ} (h : M.IsMaximalIn A) :
    REPredIn {A.oracle} (· ∈ M) := h.1

/-- An $A$-maximal set has infinite complement. -/
theorem IsMaximalIn.infinite_compl {M A : Set ℕ} (h : M.IsMaximalIn A) : Mᶜ.Infinite := h.2.1

/-- An $A$-maximal set cannot be split into two infinite pieces by an $A$-c.e. superset. -/
theorem IsMaximalIn.finite_sdiff_or_finite_compl {M A : Set ℕ} (h : M.IsMaximalIn A)
    {W : Set ℕ} (hW : REPredIn {A.oracle} (· ∈ W)) (hMW : M ⊆ W) :
    (W \ M).Finite ∨ Wᶜ.Finite := h.2.2 W hW hMW

/-- A set `M : Set ℕ` is **maximal** (`M.IsCEMaximal`) if `M` is c.e., `Mᶜ` is infinite, and every
c.e. superset `W ⊇ M` satisfies `(W \ M).Finite` or `Wᶜ.Finite`. -/
def IsCEMaximal (M : Set ℕ) : Prop :=
  REPred (· ∈ M) ∧ Mᶜ.Infinite ∧
    ∀ W : Set ℕ, REPred (· ∈ W) → M ⊆ W → (W \ M).Finite ∨ Wᶜ.Finite

/-- Definitional unfolding of `Set.IsCEMaximal`. -/
theorem isCEMaximal_def (M : Set ℕ) :
    M.IsCEMaximal = (REPred (· ∈ M) ∧ Mᶜ.Infinite ∧
      ∀ W : Set ℕ, REPred (· ∈ W) → M ⊆ W → (W \ M).Finite ∨ Wᶜ.Finite) := by rfl

/-- Equivalence characterization of `Set.IsCEMaximal`. -/
@[simp, grind =] theorem isCEMaximal_iff {M : Set ℕ} :
    M.IsCEMaximal ↔ REPred (· ∈ M) ∧ Mᶜ.Infinite ∧
      ∀ W : Set ℕ, REPred (· ∈ W) → M ⊆ W → (W \ M).Finite ∨ Wᶜ.Finite := Iff.rfl

/-- Every maximal set is computably enumerable. -/
theorem IsCEMaximal.rePred {M : Set ℕ} (h : M.IsCEMaximal) : REPred (· ∈ M) := h.1

/-- Every maximal set has infinite complement. -/
theorem IsCEMaximal.infinite_compl {M : Set ℕ} (h : M.IsCEMaximal) : Mᶜ.Infinite := h.2.1

/-- Every c.e. superset of a maximal set differs finitely from `M` or is cofinite. -/
theorem IsCEMaximal.finite_sdiff_or_finite_compl {M : Set ℕ} (h : M.IsCEMaximal)
    {W : Set ℕ} (hW : REPred (· ∈ W)) (hMW : M ⊆ W) : (W \ M).Finite ∨ Wᶜ.Finite := h.2.2 W hW hMW

/-- Maximality relative to the empty oracle `∅` coincides with unrelativized c.e. maximality. -/
@[simp, grind =] theorem isMaximalIn_empty_iff {M : Set ℕ} : M.IsMaximalIn ∅ ↔ M.IsCEMaximal := by
  rw [isMaximalIn_iff, isCEMaximal_iff]
  refine and_congr rePredIn_empty_oracle_iff (and_congr_right fun _ ↦ forall_congr' fun W ↦ ?_)
  rw [rePredIn_empty_oracle_iff]

/-- Single-oracle program characterization of `Set.IsMaximalIn`. -/
theorem isMaximalIn_iff_forall_code {M A : Set ℕ} :
    M.IsMaximalIn A ↔ REPredIn {A.oracle} (· ∈ M) ∧ Mᶜ.Infinite ∧
      ∀ c : TauCeti.Oracle.Single.Code,
        M ⊆ {x | (TauCeti.Oracle.Single.Code.eval A.oracle c x).Dom} →
          ({x | (TauCeti.Oracle.Single.Code.eval A.oracle c x).Dom} \ M).Finite ∨
            {x | (TauCeti.Oracle.Single.Code.eval A.oracle c x).Dom}ᶜ.Finite := by
  rw [isMaximalIn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hall c hMc ↦ ?_, fun hcode W hW ↦ ?_⟩
  · exact hall _ (rePredIn_singleton_iff_exists_code.mpr ⟨c, fun x ↦ by simp⟩) hMc
  · obtain ⟨c, hc⟩ := rePredIn_singleton_iff_exists_code.mp hW
    have hW_eq : W = {x | (TauCeti.Oracle.Single.Code.eval A.oracle c x).Dom} := by
      ext x; simpa using hc x
    exact hW_eq ▸ hcode c

/-- Partial-recursive code characterization of `Set.IsCEMaximal`. -/
theorem isCEMaximal_iff_forall_code {M : Set ℕ} :
    M.IsCEMaximal ↔ REPred (· ∈ M) ∧ Mᶜ.Infinite ∧
      ∀ c : Nat.Partrec.Code, M ⊆ {x | (c.eval x).Dom} →
        ({x | (c.eval x).Dom} \ M).Finite ∨ {x | (c.eval x).Dom}ᶜ.Finite := by
  rw [isCEMaximal_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hall c hMc ↦ ?_, fun hcode W hW ↦ ?_⟩
  · exact hall _ (Partrec.nat_iff.mpr (Nat.Partrec.Code.exists_code.mpr ⟨c, rfl⟩)).dom_re hMc
  · have hW0 := hW.map (Computable.const (0 : ℕ)).to₂
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hW0)
    have hW_eq : W = {x | (c.eval x).Dom} := by ext x; simp [congrFun hc x, Part.assert]
    exact hW_eq ▸ hcode c

/-! ### Oracle Congruence, Finite Modifications, and Immunity -/

/-- Turing-equivalent oracles define the same $A$-maximal sets (forward direction). -/
theorem IsMaximalIn.congr_oracle {M A₁ A₂ : Set ℕ} (hM : M.IsMaximalIn A₁)
    (hA : A₁.oracle ≡ᵀ A₂.oracle) : M.IsMaximalIn A₂ :=
  ⟨rePredIn_mono_oracle hA.1 hM.rePredIn, hM.infinite_compl,
    fun _ hW hMW ↦ hM.finite_sdiff_or_finite_compl (rePredIn_mono_oracle hA.2 hW) hMW⟩

/-- Equivalence of `Set.IsMaximalIn` under Turing equivalence of the oracle. -/
theorem isMaximalIn_congr_oracle {M A₁ A₂ : Set ℕ} (hA : A₁.oracle ≡ᵀ A₂.oracle) :
    M.IsMaximalIn A₁ ↔ M.IsMaximalIn A₂ :=
  ⟨fun h ↦ h.congr_oracle hA, fun h ↦ h.congr_oracle hA.symm⟩

/-- Relative to any computable set `A`, $A$-maximality coincides with unrelativized maximality. -/
theorem isMaximalIn_iff_isCEMaximal_of_computablePred {M A : Set ℕ}
    (hA : ComputablePred (· ∈ A)) : M.IsMaximalIn A ↔ M.IsCEMaximal :=
  (isMaximalIn_congr_oracle ⟨(A.turingReducible_empty_iff).mpr hA,
    Set.empty_turingReducible A.oracle⟩).trans isMaximalIn_empty_iff

/-- Modifying an $A$-maximal set on finitely many elements preserves $A$-maximality. -/
theorem IsMaximalIn.of_symmDiff_finite {M₁ M₂ A : Set ℕ} (hM₁ : M₁.IsMaximalIn A)
    (h : (symmDiff M₁ M₂).Finite) : M₂.IsMaximalIn A := by
  classical
  rw [symmDiff_def] at h
  have hF_neg : (M₁ \ M₂).Finite := h.subset subset_union_left
  have hF_pos : (M₂ \ M₁).Finite := h.subset subset_union_right
  have hM₂_eq : (M₁ ∪ (M₂ \ M₁)) \ (M₁ \ M₂) = M₂ := by
    ext x; by_cases hx₁ : x ∈ M₁ <;> by_cases hx₂ : x ∈ M₂ <;> simp [hx₁, hx₂]
  have hM₂_re : REPredIn {A.oracle} (· ∈ M₂) := by
    rw [← hM₂_eq]
    exact (rePredIn_setOracle_or hM₁.rePredIn
      (PaperLib.Computability.ComputablePred.computablePredIn hF_pos.computablePred_mem).rePredIn
      ).and
      (PaperLib.Computability.ComputablePred.computablePredIn
        hF_neg.computablePred_mem.not).rePredIn
  have hM₂_inf : M₂ᶜ.Infinite := (hM₁.infinite_compl.sdiff hF_pos).mono <| by
    rintro x ⟨hx₁, hxF⟩ hx₂; exact hxF ⟨hx₂, hx₁⟩
  refine ⟨hM₂_re, hM₂_inf, fun W hW hM₂W ↦ ?_⟩
  let W' : Set ℕ := W ∪ (M₁ \ M₂)
  have hW'_re : REPredIn {A.oracle} (· ∈ W') :=
    rePredIn_setOracle_or hW
      (PaperLib.Computability.ComputablePred.computablePredIn hF_neg.computablePred_mem).rePredIn
  have hM₁W' : M₁ ⊆ W' := fun x hx₁ ↦
    if hx₂ : x ∈ M₂ then Or.inl (hM₂W hx₂) else Or.inr ⟨hx₁, hx₂⟩
  rcases hM₁.finite_sdiff_or_finite_compl hW'_re hM₁W' with hdiff | hcof
  · refine Or.inl ((hdiff.union hF_neg).subset fun x hx ↦ ?_)
    exact if hx₁ : x ∈ M₁ then Or.inr ⟨hx₁, hx.2⟩ else Or.inl ⟨Or.inl hx.1, hx₁⟩
  · refine Or.inr ((hcof.union hF_neg).subset fun x hxW ↦ ?_)
    exact if hxF : x ∈ M₁ \ M₂ then Or.inr hxF else Or.inl fun hxW' ↦ hxW'.elim hxW hxF

/-- $A$-maximality is invariant under finite symmetric difference. -/
theorem isMaximalIn_congr_symmDiff_finite {M₁ M₂ A : Set ℕ} (h : (symmDiff M₁ M₂).Finite) :
    M₁.IsMaximalIn A ↔ M₂.IsMaximalIn A :=
  ⟨fun hM₁ ↦ hM₁.of_symmDiff_finite h,
    fun hM₂ ↦ hM₂.of_symmDiff_finite (symmDiff_comm M₁ M₂ ▸ h)⟩

/-- Maximality is invariant under finite symmetric difference. -/
theorem isCEMaximal_congr_symmDiff_finite {M₁ M₂ : Set ℕ} (h : (symmDiff M₁ M₂).Finite) :
    M₁.IsCEMaximal ↔ M₂.IsCEMaximal := by
  rw [← isMaximalIn_empty_iff, ← isMaximalIn_empty_iff]; exact isMaximalIn_congr_symmDiff_finite h

/-- Adjoining a finite set to an $A$-maximal set preserves $A$-maximality. -/
theorem IsMaximalIn.union_finite {M F A : Set ℕ} (hM : M.IsMaximalIn A) (hF : F.Finite) :
    (M ∪ F).IsMaximalIn A :=
  hM.of_symmDiff_finite <| hF.subset fun _ hx ↦
    hx.elim (fun ⟨hxM, hxUF⟩ ↦ absurd (Or.inl hxM) hxUF) fun ⟨hxUF, hxM⟩ ↦ hxUF.resolve_left hxM

/-- Removing a finite set from an $A$-maximal set preserves $A$-maximality. -/
theorem IsMaximalIn.diff_finite {M F A : Set ℕ} (hM : M.IsMaximalIn A) (hF : F.Finite) :
    (M \ F).IsMaximalIn A :=
  hM.of_symmDiff_finite <| hF.subset fun _ hx ↦
    hx.elim (fun ⟨hxM, hxDF⟩ ↦ Classical.byContradiction fun hxF ↦ hxDF ⟨hxM, hxF⟩)
      fun ⟨hxDF, hxM⟩ ↦ absurd hxDF.1 hxM

/-- The complement `Mᶜ` of an $A$-maximal set `M` contains no infinite $A$-c.e. subset. -/
theorem IsMaximalIn.finite_of_rePredIn_subset_compl {M A U : Set ℕ} (hM : M.IsMaximalIn A)
    (hU : REPredIn {A.oracle} (· ∈ U)) (hUM : U ⊆ Mᶜ) : U.Finite := by
  classical
  by_contra hUinf
  replace hUinf : U.Infinite := not_finite.mp hUinf
  have hA_eq : A.oracle = ((A.indicator (1 : ℕ → ℕ) : ℕ → ℕ) : ℕ →. ℕ) :=
    funext fun n ↦ A.oracle_apply n
  obtain ⟨q, hq, hUq⟩ := rePredIn_singleton_coe_iff.mp (hA_eq ▸ hU)
  obtain ⟨b, hb, hqb⟩ := computablePredIn_iff.mp hq
  rw [← hA_eq] at hb
  have hU_iff : ∀ x, x ∈ U ↔ ∃ s, b (x, s) = true := fun x ↦
    (hUq x).trans (exists_congr fun s ↦ hqb (x, s))
  have hEx0 : ∃ m : ℕ, b (m.unpair.2, m.unpair.1) = true := by
    obtain ⟨x, hxU⟩ := hUinf.nonempty; obtain ⟨s, hs⟩ := (hU_iff x).mp hxU
    exact ⟨Nat.pair s x, by simpa [Nat.unpair_pair] using hs⟩
  have hExStep : ∀ k : ℕ, ∃ m : ℕ,
      (decide (k < m.unpair.2) && b (m.unpair.2, m.unpair.1)) = true := fun k ↦ by
    obtain ⟨x, hxU, hkx⟩ := hUinf.exists_gt k; obtain ⟨s, hs⟩ := (hU_iff x).mp hxU
    exact ⟨Nat.pair s x, by simp [Nat.unpair_pair, hkx, hs]⟩
  have hTestComp : ComputableIn {A.oracle}
      (fun p : ℕ × ℕ ↦ decide (p.1 < p.2.unpair.2) && b (p.2.unpair.2, p.2.unpair.1)) := by
    have hunp₁ : ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦ p.2.unpair.1) :=
      (Primrec.fst.comp Primrec.unpair).computableIn.comp ComputableIn.snd
    have hunp₂ : ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦ p.2.unpair.2) :=
      (Primrec.snd.comp Primrec.unpair).computableIn.comp ComputableIn.snd
    exact Primrec.and.computableIn.comp
      ((Primrec.nat_lt.decide.computableIn.comp (ComputableIn.fst.pair hunp₂)).pair
        (hb.comp (hunp₂.pair hunp₁)))
  let step : ℕ → ℕ := fun k ↦ (Nat.find (hExStep k)).unpair.2
  have hStepComp : ComputableIn {A.oracle} step :=
    (Primrec.snd.comp Primrec.unpair).computableIn.comp (computableIn_find_bool hTestComp hExStep)
  let r : ℕ → ℕ := fun n ↦
    Nat.rec (motive := fun _ ↦ ℕ) (Nat.find hEx0).unpair.2 (fun _ ih ↦ step ih) n
  have hrComp : ComputableIn {A.oracle} r :=
    ComputableIn.nat_rec (h := fun _ p ↦ step p.2) ComputableIn.id
      (ComputableIn.const (Nat.find hEx0).unpair.2)
      (hStepComp.comp (ComputableIn.snd.comp ComputableIn.snd))
  have hrMono : StrictMono r := strictMono_nat_of_lt_succ fun n ↦
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Nat.find_spec (hExStep (r n)))).1
  have hrMem : ∀ n, r n ∈ U := fun n ↦ by
    cases n with
    | zero => exact (hU_iff _).mpr ⟨_, Nat.find_spec hEx0⟩
    | succ n =>
      exact (hU_iff _).mpr ⟨_, (Bool.and_eq_true_iff.mp (Nat.find_spec (hExStep (r n)))).2⟩
  let r₀ : ℕ → ℕ := fun k ↦ r (2 * k)
  let r₁ : ℕ → ℕ := fun k ↦ r (2 * k + 1)
  have hr₀Mono : StrictMono r₀ := fun i j hij ↦ hrMono (by change 2 * i < 2 * j; omega)
  have hr₁Mono : StrictMono r₁ := fun i j hij ↦ hrMono (by change 2 * i + 1 < 2 * j + 1; omega)
  have hR₀_comp : ComputablePredIn {A.oracle} (· ∈ Set.range r₀) := by
    rw [computablePredIn_singleton_iff_turingReducible_oracle,
      ← (Set.infinite_range_of_injective hr₀Mono.injective).computableIn_nth_iff_turingReducible,
      hr₀Mono.nth_mem_range]
    exact hrComp.comp Primrec.nat_double.computableIn
  let W : Set ℕ := M ∪ Set.range r₀
  have hW_re : REPredIn {A.oracle} (· ∈ W) :=
    rePredIn_setOracle_or hM.rePredIn hR₀_comp.rePredIn
  have hWM_eq : W \ M = Set.range r₀ := by
    ext x; simp only [W, mem_sdiff, mem_union, mem_range]
    refine ⟨fun ⟨hx, hxM⟩ ↦ hx.resolve_left hxM, ?_⟩
    rintro ⟨k, rfl⟩; exact ⟨Or.inr ⟨k, rfl⟩, hUM (hrMem (2 * k))⟩
  have hR₁_sub : Set.range r₁ ⊆ Wᶜ := by
    rintro _ ⟨k, rfl⟩ (hxM | ⟨j, hjk⟩)
    · exact hUM (hrMem (2 * k + 1)) hxM
    · have : 2 * j = 2 * k + 1 := hrMono.injective hjk
      omega
  rcases hM.finite_sdiff_or_finite_compl hW_re subset_union_left with hfin₀ | hfin₁
  · exact Set.infinite_range_of_injective hr₀Mono.injective (hWM_eq ▸ hfin₀)
  · exact Set.infinite_range_of_injective hr₁Mono.injective (hfin₁.subset hR₁_sub)

/-- No $A$-maximal set is computable in `A`. -/
theorem IsMaximalIn.not_computablePredIn {M A : Set ℕ} (hM : M.IsMaximalIn A) :
    ¬ ComputablePredIn {A.oracle} (· ∈ M) := fun hc ↦
  hM.infinite_compl (hM.finite_of_rePredIn_subset_compl hc.not.rePredIn subset_rfl)

/-- No $A$-maximal set is Turing reducible to `A`. -/
theorem IsMaximalIn.not_turingReducible {M A : Set ℕ} (hM : M.IsMaximalIn A) :
    ¬ (M.oracle ≤ᵀ A.oracle) :=
  mt computablePredIn_singleton_iff_turingReducible_oracle.mpr hM.not_computablePredIn

/-- Every maximal set is simple. -/
theorem IsCEMaximal.simple {M : Set ℕ} (hM : M.IsCEMaximal) : M.Simple := by
  have hM₀ : M.IsMaximalIn ∅ := isMaximalIn_empty_iff.mpr hM
  exact ⟨hM.rePred, ⟨hM.infinite_compl,
    fun _ hW hWinf hWM ↦
      hWinf (hM₀.finite_of_rePredIn_subset_compl
        (PaperLib.Computability.REPred.rePredIn hW) hWM)⟩⟩

/-- No maximal set is computable. -/
theorem IsCEMaximal.not_computablePred {M : Set ℕ} (hM : M.IsCEMaximal) :
    ¬ ComputablePred (· ∈ M) := hM.simple.not_computablePred

/-- The empty set `∅` is not $A$-maximal for any oracle `A`. -/
theorem not_isMaximalIn_empty (A : Set ℕ) : ¬ (∅ : Set ℕ).IsMaximalIn A :=
  fun h ↦ h.not_computablePredIn (computablePredIn_const_false _)

/-- The universal set `Set.univ` is not $A$-maximal for any oracle `A`. -/
theorem not_isMaximalIn_univ (A : Set ℕ) : ¬ (Set.univ : Set ℕ).IsMaximalIn A :=
  fun h ↦ h.infinite_compl (by simp)

/-- The empty set `∅` is not maximal. -/
theorem not_isCEMaximal_empty : ¬ (∅ : Set ℕ).IsCEMaximal :=
  isMaximalIn_empty_iff.not.mp (not_isMaximalIn_empty ∅)

/-- The universal set `Set.univ` is not maximal. -/
theorem not_isCEMaximal_univ : ¬ (Set.univ : Set ℕ).IsCEMaximal :=
  isMaximalIn_empty_iff.not.mp (not_isMaximalIn_univ ∅)

/-! ### Martin's Dense Simplicity Theorem (1963) -/

private def martinStepCode (b ms acc : ℕ) : ℕ :=
  let rem := Nat.ldiff b ms
  if Nat.ldiff acc ms = 0 ∧ 2 ≤ rem.bitIndices.length then
    acc ||| 2 ^ (Nat.leastBitIndex rem).getD 0
  else acc

private lemma primrec_martinStepCode :
    Primrec fun p : ℕ × ℕ × ℕ ↦ martinStepCode p.1 p.2.1 p.2.2 := by
  have hb : Primrec fun p : ℕ × ℕ × ℕ ↦ p.1 := Primrec.fst
  have hms : Primrec fun p : ℕ × ℕ × ℕ ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hacc : Primrec fun p : ℕ × ℕ × ℕ ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hrem : Primrec fun p : ℕ × ℕ × ℕ ↦ Nat.ldiff p.1 p.2.1 := Primrec.nat_ldiff.comp hb hms
  have hcond : PrimrecPred fun p : ℕ × ℕ × ℕ ↦
      Nat.ldiff p.2.2 p.2.1 = 0 ∧ 2 ≤ (Nat.ldiff p.1 p.2.1).bitIndices.length :=
    (Primrec.eq.comp (Primrec.nat_ldiff.comp hacc hms) (Primrec.const 0)).and
      (Primrec.nat_le.comp (Primrec.const 2)
        (Primrec.list_length.comp (Primrec.nat_bitIndices.comp hrem)))
  have hmin : Primrec fun p : ℕ × ℕ × ℕ ↦ (Nat.leastBitIndex (Nat.ldiff p.1 p.2.1)).getD 0 :=
    Primrec.option_getD.comp (Primrec.nat_leastBitIndex.comp hrem) (Primrec.const 0)
  exact Primrec.ite hcond
    (Primrec.nat_lor.comp hacc (Primrec.nat_pow.comp (Primrec.const 2) hmin)) hacc

private lemma equivBitIndices_two_pow (x : ℕ) : Finset.equivBitIndices (2 ^ x) = {x} := by
  apply Finset.equivBitIndices.symm.injective; simp [Finset.equivBitIndices_symm_apply]

private lemma card_equivBitIndices_eq_length_bitIndices (n : ℕ) :
    (Finset.equivBitIndices n).card = n.bitIndices.length := by
  rw [Finset.equivBitIndices_apply, List.toFinset_card_of_nodup Nat.bitIndices_nodup]

private noncomputable def minSdiff (B Ms : Finset ℕ) : ℕ :=
  (Nat.leastBitIndex (Nat.ldiff (Finset.equivBitIndices.symm B)
    (Finset.equivBitIndices.symm Ms))).getD 0

private lemma equivBitIndices_martinStepCode (B Ms Acc : Finset ℕ) :
    Finset.equivBitIndices
        (martinStepCode (Finset.equivBitIndices.symm B)
          (Finset.equivBitIndices.symm Ms) (Finset.equivBitIndices.symm Acc)) =
      if Acc ⊆ Ms ∧ 2 ≤ (B \ Ms).card then insert (minSdiff B Ms) Acc else Acc := by
  let b := Finset.equivBitIndices.symm B; let ms := Finset.equivBitIndices.symm Ms
  let acc := Finset.equivBitIndices.symm Acc
  have hsub : Nat.ldiff acc ms = 0 ↔ Acc ⊆ Ms := by
    rw [← Finset.equivBitIndices.apply_eq_iff_eq, Finset.equivBitIndices_ldiff,
      Finset.equivBitIndices.apply_symm_apply, Finset.equivBitIndices.apply_symm_apply]
    simp [Finset.sdiff_eq_empty_iff_subset]
  have hcard : (Nat.ldiff b ms).bitIndices.length = (B \ Ms).card := by
    rw [← card_equivBitIndices_eq_length_bitIndices, Finset.equivBitIndices_ldiff,
      Finset.equivBitIndices.apply_symm_apply, Finset.equivBitIndices.apply_symm_apply]
  have hcond : (Nat.ldiff acc ms = 0 ∧ 2 ≤ (Nat.ldiff b ms).bitIndices.length) ↔
      (Acc ⊆ Ms ∧ 2 ≤ (B \ Ms).card) := by rw [hsub, hcard]
  change Finset.equivBitIndices (martinStepCode b ms acc) = _; dsimp only [martinStepCode]
  by_cases h1 : Nat.ldiff acc ms = 0 ∧ 2 ≤ (Nat.ldiff b ms).bitIndices.length
  · have h2 : Acc ⊆ Ms ∧ 2 ≤ (B \ Ms).card := hcond.mp h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
      Finset.equivBitIndices_lor, equivBitIndices_two_pow,
      Finset.equivBitIndices.apply_symm_apply, Finset.union_comm, Finset.singleton_union]; rfl
  · have h2 : ¬ (Acc ⊆ Ms ∧ 2 ≤ (B \ Ms).card) := mt hcond.mpr h1
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    exact Finset.equivBitIndices.apply_symm_apply Acc

private lemma minSdiff_mem_sdiff {B Ms : Finset ℕ} (hcard : 2 ≤ (B \ Ms).card) :
    minSdiff B Ms ∈ B \ Ms := by
  let rem := Nat.ldiff (Finset.equivBitIndices.symm B) (Finset.equivBitIndices.symm Ms)
  have hrem_eq : Finset.equivBitIndices rem = B \ Ms := by
    rw [Finset.equivBitIndices_ldiff, Finset.equivBitIndices.apply_symm_apply,
      Finset.equivBitIndices.apply_symm_apply]
  have hne : rem ≠ 0 := by intro h0; rw [← hrem_eq, h0] at hcard; simp at hcard
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (mt (Nat.leastBitIndex_eq_none_iff rem).mp hne)
  have hk_mem : k ∈ B \ Ms := hrem_eq ▸ ((Nat.leastBitIndex_eq_some_iff rem k).mp hk).1
  have hget : minSdiff B Ms = k := by change (Nat.leastBitIndex rem).getD 0 = k; rw [hk]; rfl
  rwa [hget]

private lemma exists_stage_superset {S : ℕ → Finset ℕ} (hS : Monotone S) {F : Finset ℕ}
    (hF : (F : Set ℕ) ⊆ ⋃ s, (S s : Set ℕ)) : ∃ s₀, ∀ s ≥ s₀, F ⊆ S s := by
  have hex : ∀ x : F, ∃ s, x.val ∈ S s := fun x ↦ mem_iUnion.mp (hF x.property)
  refine ⟨F.attach.sup fun x ↦ (hex x).choose, fun s hs x hx ↦ ?_⟩
  exact hS ((Finset.le_sup (f := fun z ↦ (hex z).choose) (Finset.mem_attach _ ⟨x, hx⟩)).trans hs)
    (hex ⟨x, hx⟩).choose_spec

private lemma exists_monotone_stageLimit_code {M A : Set ℕ} (hM : REPredIn {A.oracle} (· ∈ M)) :
    ∃ (MStage : ℕ → Finset ℕ) (mCode : ℕ → ℕ),
      Monotone MStage ∧ TauCeti.Enumeration.stageLimit MStage = M ∧
        ComputableIn {A.oracle} mCode ∧
        ∀ s, mCode s = Finset.equivBitIndices.symm (MStage s) := by
  obtain ⟨cM, hcM⟩ := rePredIn_singleton_iff_exists_code.mp hM
  let MStage : ℕ → Finset ℕ := PaperLib.Oracle.Single.Code.domStage
    (TauCeti.Oracle.Single.Code.setAnswers A) cM
  have hLim : TauCeti.Enumeration.stageLimit MStage = M := by
    rw [PaperLib.Oracle.Single.Code.stageLimit_domStage_setAnswers]
    ext x; simpa using (hcM x).symm
  have hind : ComputableIn₂ {A.oracle} (fun (_ : Unit) (z : ℕ) ↦ A.indicator (1 : ℕ → ℕ) z) :=
    A.computableIn_indicator.comp ComputableIn.snd
  have hl : ComputableIn {A.oracle} (fun s : ℕ ↦ (List.range s).map (A.indicator 1)) :=
    hind.list_range_map.comp ((ComputableIn.const ()).pair ComputableIn.id)
  have hdom := PaperLib.Oracle.Single.Code.primrec_domStage_list.computableIn.comp
    (hl.pair ((ComputableIn.const cM).pair ComputableIn.id))
  refine ⟨MStage, fun s ↦ Finset.equivBitIndices.symm (MStage s),
    PaperLib.Oracle.Single.Code.monotone_domStage _ cM, hLim, ?_, fun _ ↦ rfl⟩
  refine hdom.of_eq fun s ↦ congrArg Part.some (congrArg Finset.equivBitIndices.symm ?_)
  ext x; dsimp only [id_eq]
  rw [PaperLib.Oracle.Single.Code.mem_domStage, PaperLib.Oracle.Single.Code.mem_domStage,
    TauCeti.Oracle.Single.Code.evaln_range_map]
  have hans : (fun z ↦ some (A.indicator 1 z)) = TauCeti.Oracle.Single.Code.setAnswers A :=
    funext fun z ↦ (TauCeti.Oracle.Single.Code.setAnswers_apply A z).symm
  rw [hans]

private lemma computableIn_iter_step {G : Set (ℕ →. ℕ)} {bCode mCode : ℕ → ℕ}
    {step : ℕ → ℕ → ℕ → ℕ} (hstep_prim : Primrec fun p : ℕ × ℕ × ℕ ↦ step p.1 p.2.1 p.2.2)
    (hb : ComputableIn G bCode) (hm : ComputableIn G mCode) :
    ComputableIn G (fun p : ℕ × ℕ ↦
      Nat.rec (motive := fun _ ↦ ℕ) 0 (fun s acc ↦ step (bCode p.1) (mCode s) acc) p.2) := by
  have hp1 : ComputableIn G (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ bCode q.1.1) :=
    hb.comp (ComputableIn.fst.comp ComputableIn.fst)
  have hq1 : ComputableIn G (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ mCode q.2.1) :=
    hm.comp (ComputableIn.fst.comp ComputableIn.snd)
  have hq2 : ComputableIn G (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ q.2.2) :=
    ComputableIn.snd.comp ComputableIn.snd
  have hstep :
      ComputableIn₂ G (fun p : ℕ × ℕ ↦ fun q : ℕ × ℕ ↦ step (bCode p.1) (mCode q.1) q.2) :=
    (hstep_prim.computableIn.comp (hp1.pair (hq1.pair hq2))).of_eq fun _ ↦ rfl
  exact ComputableIn.nat_rec ComputableIn.snd (ComputableIn.const 0) hstep

private lemma computablePredIn_mem_equivBitIndices_unpair {G : Set (ℕ →. ℕ)} {eCode : ℕ × ℕ → ℕ}
    (heCode : ComputableIn G eCode) :
    ComputablePredIn G
      (fun p : ℕ × ℕ ↦ p.1 ∈ Finset.equivBitIndices (eCode (p.2.unpair.1, p.2.unpair.2))) := by
  have he : ComputableIn G (fun p : ℕ × ℕ ↦ eCode (p.2.unpair.1, p.2.unpair.2)) :=
    (heCode.comp (((Primrec.fst.comp Primrec.unpair).computableIn.comp ComputableIn.snd).pair
      ((Primrec.snd.comp Primrec.unpair).computableIn.comp ComputableIn.snd))).of_eq fun _ ↦ rfl
  exact computablePredIn_iff.mpr ⟨fun p ↦ (eCode (p.2.unpair.1, p.2.unpair.2)).testBit p.1,
    (Primrec.nat_testBit.computableIn.comp (he.pair ComputableIn.fst)).of_eq fun _ ↦ rfl,
    fun _ ↦ by simp⟩

private lemma exists_martin_stage_family {A : Set ℕ} {BFin MStage : ℕ → Finset ℕ}
    {bCode mCode : ℕ → ℕ} (hbCodeComp : ComputableIn {A.oracle} bCode)
    (hbCodeEq : ∀ m, Finset.equivBitIndices.symm (BFin m) = bCode m)
    (hmCodeComp : ComputableIn {A.oracle} mCode)
    (hmCodeEq : ∀ s, mCode s = Finset.equivBitIndices.symm (MStage s)) :
    ∃ E : ℕ → ℕ → Finset ℕ,
      ComputablePredIn {A.oracle} (fun p : ℕ × ℕ ↦ p.1 ∈ E p.2.unpair.1 p.2.unpair.2) ∧
      (∀ m, E m 0 = ∅) ∧ ∀ m s, E m (s + 1) =
        if E m s ⊆ MStage s ∧ 2 ≤ (BFin m \ MStage s).card then
          insert (minSdiff (BFin m) (MStage s)) (E m s)
        else E m s := by
  obtain ⟨eCode, heCodeComp, he0, heSucc⟩ : ∃ eCode : ℕ × ℕ → ℕ,
      ComputableIn {A.oracle} eCode ∧ (∀ m, eCode (m, 0) = 0) ∧
        ∀ m s, eCode (m, s + 1) = martinStepCode (bCode m) (mCode s) (eCode (m, s)) :=
    ⟨_, computableIn_iter_step primrec_martinStepCode hbCodeComp hmCodeComp,
      fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  refine ⟨fun m s ↦ Finset.equivBitIndices (eCode (m, s)),
    computablePredIn_mem_equivBitIndices_unpair heCodeComp,
    fun m ↦ by simp [he0 m], fun m s ↦ ?_⟩
  have hAcc := equivBitIndices_martinStepCode (BFin m) (MStage s)
    (Finset.equivBitIndices (eCode (m, s)))
  rw [Finset.equivBitIndices.symm_apply_apply] at hAcc
  dsimp only; rw [heSucc m s, ← hbCodeEq m, hmCodeEq s]; exact hAcc

private lemma martin_case_infinite {M A : Set ℕ} [DecidablePred (· ∈ M)] (hM : M.IsMaximalIn A)
    {BFin : ℕ → Finset ℕ} {bCode blockOf : ℕ → ℕ}
    (hbCodeComp : ComputableIn {A.oracle} bCode)
    (hbCodeEq : ∀ m, Finset.equivBitIndices.symm (BFin m) = bCode m)
    (hBlockEq : ∀ {x m}, x ∈ BFin m → blockOf x = m)
    (hI2 : {m : ℕ | 2 ≤ ((BFin m).filter (· ∉ M)).card}.Infinite) : False := by
  obtain ⟨MStage, mCode, hMStageMono, hMStageLim, hmCodeComp, hmCodeEq⟩ :=
    exists_monotone_stageLimit_code hM.rePredIn
  obtain ⟨E, hMemE_comp, hE0, hEStep⟩ :=
    exists_martin_stage_family hbCodeComp hbCodeEq hmCodeComp hmCodeEq
  have hEMono : ∀ m, Monotone (E m) := fun m ↦ monotone_nat_of_le_succ fun s ↦ by
    rw [hEStep m s]; split_ifs <;> simp [Finset.subset_insert]
  have hESub : ∀ m s, E m s ⊆ BFin m := fun m s ↦ by
    induction s with
    | zero => simp [hE0 m]
    | succ s ih =>
      rw [hEStep m s]; split_ifs with h
      · exact Finset.insert_subset (Finset.sdiff_subset (minSdiff_mem_sdiff h.2)) ih
      · exact ih
  have hEInv : ∀ m s, (E m s \ MStage s).card ≤ 1 := fun m s ↦ by
    induction s with
    | zero => simp [hE0 m]
    | succ s ih =>
      rw [hEStep m s]; split_ifs with h
      · have hsub : insert (minSdiff (BFin m) (MStage s)) (E m s) \ MStage (s + 1) ⊆
            {minSdiff (BFin m) (MStage s)} := fun x hx ↦ by
          rw [Finset.mem_sdiff, Finset.mem_insert] at hx
          exact hx.1.elim (fun hxeq ↦ by simp [hxeq])
            fun hxE ↦ absurd (hMStageMono (Nat.le_succ s) (h.1 hxE)) hx.2
        exact (Finset.card_le_card hsub).trans (by simp)
      · exact (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl
          (hMStageMono (Nat.le_succ s)))).trans ih
  let ELim : ℕ → Set ℕ := fun m ↦ ⋃ s : ℕ, (E m s : Set ℕ)
  have hSplitBlock : ∀ m, 2 ≤ ((BFin m).filter (· ∉ M)).card →
      (∃ x ∈ BFin m, x ∈ ELim m ∧ x ∉ M) ∧ (∃ y ∈ BFin m, y ∉ ELim m ∧ y ∉ M) := by
    intro m hmI2
    have hELimFin : (ELim m).Finite :=
      (BFin m).finite_toSet.subset (iUnion_subset fun s ↦ hESub m s)
    obtain ⟨s₁, hs₁_sub⟩ := exists_stage_superset (hEMono m)
      (F := hELimFin.toFinset) (by simp [ELim])
    have hs₁ : ∀ s ≥ s₁, E m s = hELimFin.toFinset := fun s hs ↦
      Finset.Subset.antisymm (fun _ hx ↦ hELimFin.mem_toFinset.mpr (mem_iUnion.mpr ⟨s, hx⟩))
        (hs₁_sub s hs)
    let BM : Finset ℕ := (BFin m).filter (· ∈ M)
    obtain ⟨s₂, hs₂_sub⟩ := exists_stage_superset hMStageMono (F := BM) fun x hx ↦ by
      have hxM : x ∈ TauCeti.Enumeration.stageLimit MStage :=
        hMStageLim.symm ▸ (Finset.mem_filter.mp hx).2
      exact mem_iUnion.mpr (TauCeti.Enumeration.mem_stageLimit.mp hxM)
    let sStar := max s₁ s₂
    have hE_eq : E m sStar = hELimFin.toFinset := hs₁ sStar (le_max_left _ _)
    have hE_next : E m (sStar + 1) = E m sStar :=
      (hs₁ (sStar + 1) ((le_max_left _ _).trans (Nat.le_succ _))).trans hE_eq.symm
    have hBM_eq : BFin m ∩ MStage sStar = BM := Finset.Subset.antisymm
      (fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).1,
        hMStageLim ▸ TauCeti.Enumeration.mem_stageLimit.mpr ⟨sStar, (Finset.mem_inter.mp hx).2⟩⟩)
      (fun x hx ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).1,
        hs₂_sub sStar (le_max_right _ _) hx⟩)
    have hBsdiff : BFin m \ MStage sStar = (BFin m).filter (· ∉ M) := by
      ext x; have hx := Finset.ext_iff.mp hBM_eq x
      simp only [Finset.mem_sdiff, Finset.mem_inter, BM, Finset.mem_filter] at hx ⊢; tauto
    have hEsdiff : E m sStar \ MStage sStar = (E m sStar).filter (· ∉ M) := by
      ext x; have hxB : x ∈ E m sStar → x ∈ BFin m := fun h ↦ hESub m sStar h
      have hx := Finset.ext_iff.mp hBM_eq x
      simp only [Finset.mem_sdiff, Finset.mem_inter, BM, Finset.mem_filter] at hx ⊢; tauto
    have hcard2 : 2 ≤ (BFin m \ MStage sStar).card := hBsdiff.symm ▸ hmI2
    have hnotSub : ¬ (E m sStar ⊆ MStage sStar) := fun hsub ↦ by
      have hstep := hEStep m sStar
      rw [hE_next, ite_eq_left_of_eq_true _ _ (eq_true ⟨hsub, hcard2⟩)] at hstep
      have hmem_min := minSdiff_mem_sdiff hcard2
      have hmemE : minSdiff (BFin m) (MStage sStar) ∈ E m sStar := by
        rw [hstep]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_sdiff.mp hmem_min).2 (hsub hmemE)
    obtain ⟨x, hx_sdiff⟩ := Finset.ne_empty_iff_nonempty.mp
      (mt Finset.sdiff_eq_empty_iff_subset.mp hnotSub)
    have hx_filt : x ∈ (E m sStar).filter (· ∉ M) := hEsdiff ▸ hx_sdiff
    have hxE : x ∈ ELim m := hELimFin.mem_toFinset.mp (hE_eq ▸ (Finset.mem_filter.mp hx_filt).1)
    have hxB : x ∈ BFin m := hESub m sStar (Finset.mem_filter.mp hx_filt).1
    have hxM : x ∉ M := (Finset.mem_filter.mp hx_filt).2
    have hcardE_le : ((E m sStar).filter (· ∉ M)).card ≤ 1 := hEsdiff ▸ hEInv m sStar
    have hcardDiff : 0 < ((BFin m).filter (· ∉ M) \ (E m sStar).filter (· ∉ M)).card := by
      have hsubC : (E m sStar).filter (· ∉ M) ⊆ (BFin m).filter (· ∉ M) :=
        Finset.filter_subset_filter _ (hESub m sStar)
      have hcd := Finset.card_sdiff_of_subset hsubC
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcardDiff
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hy
    exact ⟨⟨x, hxB, hxE, hxM⟩, ⟨y, hy.1.1,
      fun hyLim ↦ hy.2 ⟨hE_eq.symm ▸ hELimFin.mem_toFinset.mpr hyLim, hy.1.2⟩, hy.1.2⟩⟩
  let W : Set ℕ := M ∪ ⋃ m : ℕ, ELim m
  have hUnion_re : REPredIn {A.oracle} (· ∈ (⋃ m : ℕ, ELim m)) := by
    refine hMemE_comp.rePredIn_exists_nat.of_eq fun x ↦ ?_
    simp only [ELim, mem_iUnion, Finset.mem_coe]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.unpair.1, k.unpair.2, hk⟩,
      fun ⟨m, s, hms⟩ ↦ ⟨Nat.pair m s, by simpa [Nat.unpair_pair] using hms⟩⟩
  have hW_re : REPredIn {A.oracle} (· ∈ W) := rePredIn_setOracle_or hM.rePredIn hUnion_re
  rcases hM.finite_sdiff_or_finite_compl hW_re subset_union_left with hfinDiff | hfinCompl
  · refine hI2 ((hfinDiff.image blockOf).subset fun m hm ↦ ?_)
    obtain ⟨⟨x, hxB, hxE, hxM⟩, -⟩ := hSplitBlock m hm
    exact ⟨x, ⟨Or.inr (mem_iUnion.mpr ⟨m, hxE⟩), hxM⟩, hBlockEq hxB⟩
  · refine hI2 ((hfinCompl.image blockOf).subset fun m hm ↦ ?_)
    obtain ⟨-, ⟨y, hyB, hyE, hyM⟩⟩ := hSplitBlock m hm
    refine ⟨y, ?_, hBlockEq hyB⟩
    rintro (hyM' | hyU)
    · exact hyM hyM'
    · obtain ⟨m', hyLim'⟩ := mem_iUnion.mp hyU; obtain ⟨s, hyEm'⟩ := mem_iUnion.mp hyLim'
      have hm' : m' = m := (hBlockEq (hESub m' s hyEm')).symm.trans (hBlockEq hyB)
      exact hyE (hm' ▸ mem_iUnion.mpr ⟨s, hyEm'⟩)

private lemma martin_case_finite {M A : Set ℕ} [DecidablePred (· ∈ M)] (hM : M.IsMaximalIn A)
    {BFin : ℕ → Finset ℕ} {blockOf : ℕ → ℕ}
    (hBlockComp : ComputableIn {A.oracle} blockOf)
    (hBlockEq : ∀ {x m}, x ∈ BFin m → blockOf x = m)
    (hSumInf : ∀ N : ℕ, ∃ n ≥ N,
      n + 1 ≤ ∑ m ∈ Finset.range (n + 1), ((BFin m).filter (· ∉ M)).card)
    (hI2 : ¬ {m : ℕ | 2 ≤ ((BFin m).filter (· ∉ M)).card}.Infinite) : False := by
  let C : ℕ → Finset ℕ := fun m ↦ (BFin m).filter (· ∉ M)
  obtain ⟨B₀, hB₀⟩ := (not_infinite.mp hI2).bddAbove
  let m₀ : ℕ := B₀ + 1
  have hCardLeOne : ∀ m ≥ m₀, (C m).card ≤ 1 := fun m hm ↦ by
    by_contra hgt; have := hB₀ (Nat.succ_le_of_lt (not_le.mp hgt)); omega
  let K : ℕ := ∑ m ∈ Finset.range m₀, (C m).card
  let I0 : Set ℕ := {m : ℕ | m₀ ≤ m ∧ (C m).card = 0}
  have hI0_fin : I0.Finite := by
    by_contra hI0_inf
    obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := (not_finite.mp hI0_inf).exists_subset_card_eq (K + 1)
    obtain ⟨n, hn₁, hsum_ge⟩ := hSumInf (max m₀ (S₀.sup id))
    have hm₀_le : m₀ ≤ n + 1 := (le_max_left m₀ _).trans (hn₁.trans (Nat.le_succ n))
    let T : Finset ℕ := Finset.range (n + 1) \ Finset.range m₀
    have hT_card : T.card = n + 1 - m₀ := by
      simp [T, Finset.card_sdiff_of_subset (Finset.range_mono hm₀_le)]
    have hS₀_T : S₀ ⊆ T := fun m hm ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.le_sup (f := id) hm).trans ((le_max_right m₀ _).trans hn₁))),
        Finset.mem_range.not.mpr (not_lt.mpr (hS₀_sub hm).1)⟩
    have hSplit : Finset.range (n + 1) = Finset.range m₀ ∪ T :=
      (Finset.union_sdiff_of_subset (Finset.range_mono hm₀_le)).symm
    have hTailLe : ∑ m ∈ T, (C m).card ≤ (n + 1 - m₀) - (K + 1) := by
      rw [← Finset.sdiff_union_of_subset hS₀_T, Finset.sum_union Finset.sdiff_disjoint]
      have hZero : ∑ m ∈ S₀, (C m).card = 0 := Finset.sum_eq_zero fun m hm ↦ (hS₀_sub hm).2
      have hOne : ∑ m ∈ T \ S₀, (C m).card ≤ (T \ S₀).card := by
        simpa using Finset.sum_le_card_nsmul (T \ S₀) (fun m ↦ (C m).card) 1 fun m hm ↦
          hCardLeOne m (not_lt.mp (Finset.mem_range.not.mp
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).2))
      rw [hZero, add_zero]
      exact hOne.trans_eq (by rw [Finset.card_sdiff_of_subset hS₀_T, hT_card, hS₀_card])
    have hS₀_le : K + 1 ≤ n + 1 - m₀ := hT_card ▸ hS₀_card ▸ Finset.card_le_card hS₀_T
    rw [hSplit, Finset.sum_union Finset.disjoint_sdiff] at hsum_ge
    change n + 1 ≤ K + ∑ m ∈ T, (C m).card at hsum_ge; omega
  obtain ⟨B₁, hB₁⟩ := hI0_fin.bddAbove
  let m₁ : ℕ := max m₀ (B₁ + 1)
  have hNonempty : ∀ m ≥ m₁, (C m).Nonempty := fun m hm ↦ by
    refine Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ ?_)
    have hmB₁ : m ≤ B₁ := hB₁ ⟨(le_max_left _ _).trans hm, h0⟩
    have : B₁ + 1 ≤ m := (le_max_right _ _).trans hm; omega
  let EEven : Set ℕ := {x : ℕ | blockOf x % 2 = 0}
  have hEvenComp : ComputablePredIn {A.oracle} (· ∈ EEven) :=
    computablePredIn_iff.mpr ⟨fun x ↦ decide (blockOf x % 2 = 0),
      (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0)).computableIn.comp hBlockComp, fun x ↦ by simp [EEven]⟩
  let W : Set ℕ := M ∪ EEven
  have hW_re : REPredIn {A.oracle} (· ∈ W) := rePredIn_setOracle_or hM.rePredIn hEvenComp.rePredIn
  rcases hM.finite_sdiff_or_finite_compl hW_re subset_union_left with hfinDiff | hfinCompl
  · obtain ⟨B, hB⟩ := (hfinDiff.image blockOf).bddAbove
    let k : ℕ := max m₁ (B + 1); obtain ⟨x, hxC⟩ := hNonempty (2 * k) (by omega)
    have hxBlk : blockOf x = 2 * k := hBlockEq (Finset.mem_filter.mp hxC).1
    have hxWM : x ∈ W \ M := ⟨Or.inr (by simp [EEven, hxBlk]), (Finset.mem_filter.mp hxC).2⟩
    have hle : 2 * k ≤ B := hxBlk ▸ hB ⟨x, hxWM, rfl⟩; omega
  · obtain ⟨B, hB⟩ := (hfinCompl.image blockOf).bddAbove
    let k : ℕ := max m₁ (B + 1); obtain ⟨y, hyC⟩ := hNonempty (2 * k + 1) (by omega)
    have hyBlk : blockOf y = 2 * k + 1 := hBlockEq (Finset.mem_filter.mp hyC).1
    have hyWc : y ∈ Wᶜ := fun hyW ↦
      hyW.elim (Finset.mem_filter.mp hyC).2 (by simp [EEven, hyBlk])
    have hle : 2 * k + 1 ≤ B := hyBlk ▸ hB ⟨y, hyWc, rfl⟩; omega

/-- **Martin's Dense Simplicity Theorem (1963).** For every oracle `A : Set ℕ`, every $A$-maximal
set `M : Set ℕ` is $A$-dense simple. -/
theorem IsMaximalIn.isDenseSimpleIn {M A : Set ℕ} (hM : M.IsMaximalIn A) :
    M.IsDenseSimpleIn A := by
  classical
  refine isDenseSimpleIn_iff.mpr ⟨hM.rePredIn, hM.infinite_compl, fun f hf ↦ ?_⟩
  by_contra hnotDom
  have hFreq : ∀ N : ℕ, ∃ n ≥ N, Nat.nth (· ∈ Mᶜ) n ≤ f n := fun N ↦ by
    rw [Filter.EventuallyLE, Filter.eventually_atTop] at hnotDom; push Not at hnotDom
    obtain ⟨n, hnN, hlt⟩ := hnotDom N; exact ⟨n, hnN, hlt.le⟩
  obtain ⟨g, hgComp, hgMono, hfg⟩ : ∃ g : ℕ → ℕ,
      ComputableIn {A.oracle} g ∧ StrictMono g ∧ ∀ n, f n ≤ g n := by
    let g₀ : ℕ → ℕ := fun n ↦
      Nat.rec (motive := fun _ ↦ ℕ) (f 0) (fun k ih ↦ max (ih + 1) (f (k + 1))) n
    have hstep : ComputableIn₂ {A.oracle}
        (fun _ : ℕ ↦ fun p : ℕ × ℕ ↦ max (p.2 + 1) (f (p.1 + 1))) :=
      Primrec.nat_max.computableIn.comp
        ((Primrec.succ.computableIn.comp (ComputableIn.snd.comp ComputableIn.snd)).pair
          (hf.comp (Primrec.succ.computableIn.comp (ComputableIn.fst.comp ComputableIn.snd))))
    exact ⟨g₀, ComputableIn.nat_rec ComputableIn.id (ComputableIn.const (f 0)) hstep,
      strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_succ_le (le_max_left _ _),
      fun n ↦ by cases n <;> simp [g₀]⟩
  obtain ⟨upper, hupperComp, hupper0, hupperSucc⟩ : ∃ upper : ℕ → ℕ,
      ComputableIn {A.oracle} upper ∧ upper 0 = 0 ∧ ∀ m, upper (m + 1) = g m + 1 := by
    have hstep : ComputableIn₂ {A.oracle} (fun _ : ℕ ↦ fun p : ℕ × ℕ ↦ g p.1 + 1) :=
      Primrec.succ.computableIn.comp (hgComp.comp (ComputableIn.fst.comp ComputableIn.snd))
    exact ⟨fun m ↦ Nat.rec (motive := fun _ ↦ ℕ) 0 (fun k _ ↦ g k + 1) m,
      ComputableIn.nat_rec ComputableIn.id (ComputableIn.const 0) hstep, rfl, fun _ ↦ rfl⟩
  have hupperMono : StrictMono upper := strictMono_nat_of_lt_succ fun m ↦ by
    cases m with
    | zero => rw [hupper0, hupperSucc 0]; exact Nat.zero_lt_succ (g 0)
    | succ m => rw [hupperSucc m, hupperSucc (m + 1)]; exact Nat.succ_lt_succ (hgMono (by omega))
  let BFin : ℕ → Finset ℕ := fun m ↦ Finset.range (upper (m + 1)) \ Finset.range (upper m)
  obtain ⟨bCode, hbCodeComp, hbCodeEq⟩ : ∃ bCode : ℕ → ℕ,
      ComputableIn {A.oracle} bCode ∧ ∀ m, Finset.equivBitIndices.symm (BFin m) = bCode m := by
    refine ⟨fun m ↦ Nat.ldiff (Finset.equivBitIndices.symm (Finset.range (upper (m + 1))))
        (Finset.equivBitIndices.symm (Finset.range (upper m))),
      Primrec.nat_ldiff.computableIn.comp
        ((Primrec.equivBitIndices_symm_range.computableIn.comp
          (hupperComp.comp Primrec.succ.computableIn)).pair
          (Primrec.equivBitIndices_symm_range.computableIn.comp hupperComp)), fun m ↦ ?_⟩
    apply Finset.equivBitIndices.injective
    rw [Finset.equivBitIndices_ldiff, Finset.equivBitIndices.apply_symm_apply,
      Finset.equivBitIndices.apply_symm_apply, Finset.equivBitIndices.apply_symm_apply]
  have hBDisj : Pairwise (Disjoint on BFin) := fun i j hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro x hxi hxj
    simp only [BFin, Finset.mem_sdiff, Finset.mem_range] at hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : upper (i + 1) ≤ upper j := hupperMono.monotone hlt; omega
    · have hle : upper (j + 1) ≤ upper i := hupperMono.monotone hgt; omega
  have hexBlock : ∀ x : ℕ, ∃ m : ℕ, decide (x < upper (m + 1)) = true := fun x ↦
    ⟨x, decide_eq_true (hupperSucc x ▸ Nat.lt_succ_of_le (hgMono.id_le x))⟩
  have hTestBlock : ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦ decide (p.1 < upper (p.2 + 1))) :=
    Primrec.nat_lt.decide.computableIn.comp
      (ComputableIn.fst.pair (hupperComp.comp (Primrec.succ.computableIn.comp ComputableIn.snd)))
  let blockOf : ℕ → ℕ := fun x ↦ Nat.find (hexBlock x)
  have hBlockComp : ComputableIn {A.oracle} blockOf := computableIn_find_bool hTestBlock hexBlock
  have hMemBlockSelf : ∀ x, x ∈ BFin (blockOf x) := fun x ↦ by
    simp only [BFin, Finset.mem_sdiff, Finset.mem_range]
    refine ⟨of_decide_eq_true (Nat.find_spec (hexBlock x)), ?_⟩
    cases hm : blockOf x with
    | zero => simp [hupper0]
    | succ k => have hlt : k < blockOf x := by omega
                simpa using Nat.find_min (hexBlock x) hlt
  have hBlockEq : ∀ {x m}, x ∈ BFin m → blockOf x = m := fun {x m} hxm ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (hBDisj hne) (hMemBlockSelf x) hxm
  let C : ℕ → Finset ℕ := fun m ↦ (BFin m).filter (· ∉ M)
  have hBiUnion : ∀ n, (Finset.range (n + 1)).biUnion BFin = Finset.range (g n + 1) := fun n ↦ by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_range, BFin, Finset.mem_sdiff]
    constructor
    · rintro ⟨m, hmn, hlt, -⟩
      exact hlt.trans_le (hupperSucc n ▸ hupperMono.monotone (Nat.succ_le_of_lt hmn))
    · intro hx; have hself := Finset.mem_sdiff.mp (hMemBlockSelf x)
      refine ⟨blockOf x, ?_, Finset.mem_range.mp hself.1,
        fun h2 ↦ hself.2 (Finset.mem_range.mpr h2)⟩
      by_contra hge
      have hle : g n + 1 ≤ upper (blockOf x) :=
        hupperSucc n ▸ hupperMono.monotone (not_lt.mp hge)
      have hxge : ¬ (x < upper (blockOf x)) := fun hlt ↦ hself.2 (Finset.mem_range.mpr hlt)
      omega
  have hSumCard : ∀ n, ∑ m ∈ Finset.range (n + 1), (C m).card =
      (Mᶜ ∩ Set.Iic (g n)).ncard := fun n ↦ by
    have hdisjC : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ) C :=
      fun i _ j _ hij ↦ (hBDisj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_biUnion hdisjC]
    have hfilt : (Finset.range (n + 1)).biUnion C =
        (Finset.range (g n + 1)).filter (· ∉ M) := by
      ext x; have hxB := Finset.ext_iff.mp (hBiUnion n) x
      simp only [C, Finset.mem_biUnion, Finset.mem_filter] at hxB ⊢
      exact ⟨fun ⟨a, ha, hx1, hx2⟩ ↦ ⟨hxB.mp ⟨a, ha, hx1⟩, hx2⟩,
        fun ⟨hx1, hx2⟩ ↦ let ⟨a, ha, hxa⟩ := hxB.mpr hx1; ⟨a, ha, hxa, hx2⟩⟩
    rw [hfilt, ← Set.ncard_coe_finset]; congr 1; ext x; simp [and_comm]
  have hSumInf : ∀ N : ℕ, ∃ n ≥ N, n + 1 ≤ ∑ m ∈ Finset.range (n + 1), (C m).card := fun N ↦ by
    obtain ⟨n, hnN, hnth⟩ := hFreq N; refine ⟨n, hnN, ?_⟩; rw [hSumCard n]
    have hlt := hM.infinite_compl.nth_le_iff_lt_ncard_inter_Iic.mp (hnth.trans (hfg n)); omega
  by_cases hI2 : {m : ℕ | 2 ≤ (C m).card}.Infinite
  · exact martin_case_infinite hM hbCodeComp hbCodeEq hBlockEq hI2
  · exact martin_case_finite hM hBlockComp hBlockEq hSumInf hI2

/-- **Martin's Dense Simplicity Theorem (unrelativized).** Every maximal c.e. set is dense
simple. -/
theorem IsCEMaximal.isDenseSimple {M : Set ℕ} (hM : M.IsCEMaximal) : M.IsDenseSimple :=
  isDenseSimpleIn_empty_iff.mp (isMaximalIn_empty_iff.mpr hM).isDenseSimpleIn

/-- Every maximal c.e. set is hypersimple. -/
theorem IsCEMaximal.hypersimple {M : Set ℕ} (hM : M.IsCEMaximal) : M.Hypersimple :=
  hM.isDenseSimple.hypersimple

/-- Post's simple set `TauCeti.postSimpleSet` is not maximal. -/
theorem not_isCEMaximal_postSimpleSet : ¬ TauCeti.postSimpleSet.IsCEMaximal :=
  fun h ↦ not_isDenseSimple_postSimpleSet h.isDenseSimple

end Set
