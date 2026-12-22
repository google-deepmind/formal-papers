module

public import PaperLib.Logic.Temporal.Operations
public import PaperLib.Logic.Temporal.EndomorphismClassification
import PaperLib.Logic.Temporal.NormalForms
import PaperLib.Logic.Temporal.GridRamsey
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Betweenness Dichotomy for Expansions of $(\mathbb{Q}; <)$

This module proves unconditionally under standard Lean axioms that any temporal structure
primitively positively defining `<` that is preserved by none of `opPp`, `dualOp opPp`, `opLl`,
or `dualOp opLl` has every polymorphism preserving `relBetw`, and hence primitively positively
defines `relBetw`.

## Main results

* `PaperLib.Temporal.lt_not_pp_not_ll_implies_ppDef_betw`: `<`-defining temporal structures
  without `opPp`, `dualOp opPp`, `opLl`, or `dualOp opLl` primitively positively define `relBetw`.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2):1–41, 2010, doi:10.1145/1667053.1667058.
-/

public section

namespace PaperLib.Temporal

open FirstOrder FirstOrder.Language PaperLib.ModelTheory PaperLib.UniversalAlgebra

private theorem fin2_fun_eq_vec {α : Type*} (f : Fin 2 → α) : f = ![f 0, f 1] := by
  ext j; fin_cases j <;> rfl

section NonBetwDichotomy

private def StepOrder (T1 T3 : GridType) (c : ℚ) (x₁ y₁ x₂ y₂ : ℚ) : Prop :=
  (x₁ ≤ c ∧ c < x₂) ∨ (x₁ ≤ c ∧ x₂ ≤ c ∧ T1.Le x₁ y₁ x₂ y₂) ∨
    (c < x₁ ∧ c < x₂ ∧ T3.Le x₁ y₁ x₂ y₂)

private theorem clean_lex12_iff {u₁ u₂ v₁ v₂ : ℚ} :
    ((u₁ < u₂ ∨ u₁ = u₂ ∧ (u₁ < u₂ ∨ u₁ = u₂ ∧ v₁ ≤ v₂)) ∧
        ¬(u₂ < u₁ ∨ u₂ = u₁ ∧ (u₂ < u₁ ∨ u₂ = u₁ ∧ v₂ ≤ v₁)) ∨
      ((u₁ < u₂ ∨ u₁ = u₂ ∧ (u₁ < u₂ ∨ u₁ = u₂ ∧ v₁ ≤ v₂)) ∧
        (u₂ < u₁ ∨ u₂ = u₁ ∧ (u₂ < u₁ ∨ u₂ = u₁ ∧ v₂ ≤ v₁))) ∧ v₁ ≤ v₂) ↔
      (u₁ < u₂ ∨ u₁ = u₂ ∧ v₁ ≤ v₂) := by
  rcases lt_trichotomy u₁ u₂ with hu | rfl | hu <;>
    rcases lt_trichotomy v₁ v₂ with hv | rfl | hv <;>
    simp_all [le_of_lt, ne_of_lt, ne_of_gt, not_le_of_gt, not_lt_of_ge]

private theorem clean_lex12Neg_iff {u₁ u₂ v₁ v₂ : ℚ} :
    ((u₁ < u₂ ∨ u₁ = u₂ ∧ (u₂ < u₁ ∨ u₂ = u₁ ∧ v₁ ≤ v₂)) ∧
        ¬(u₂ < u₁ ∨ u₂ = u₁ ∧ (u₁ < u₂ ∨ u₁ = u₂ ∧ v₂ ≤ v₁)) ∨
      ((u₁ < u₂ ∨ u₁ = u₂ ∧ (u₂ < u₁ ∨ u₂ = u₁ ∧ v₁ ≤ v₂)) ∧
        (u₂ < u₁ ∨ u₂ = u₁ ∧ (u₁ < u₂ ∨ u₁ = u₂ ∧ v₂ ≤ v₁))) ∧ v₂ ≤ v₁) ↔
      (u₁ < u₂ ∨ u₁ = u₂ ∧ v₁ ≤ v₂) := by
  rcases lt_trichotomy u₁ u₂ with hu | rfl | hu <;>
    rcases lt_trichotomy v₁ v₂ with hv | rfl | hv <;>
    simp_all [le_of_lt, ne_of_lt, ne_of_gt, not_le_of_gt, not_lt_of_ge]

private theorem clean_lex21_iff {u₁ u₂ v₁ v₂ : ℚ} :
    (v₁ < v₂ ∨ v₁ = v₂ ∧
      (((v₁ < v₂ ∨ v₁ = v₂ ∧ u₁ ≤ u₂) ∧ ¬(v₂ < v₁ ∨ v₂ = v₁ ∧ u₂ ≤ u₁)) ∨
        ((v₁ < v₂ ∨ v₁ = v₂ ∧ u₁ ≤ u₂) ∧ (v₂ < v₁ ∨ v₂ = v₁ ∧ u₂ ≤ u₁)) ∧ u₁ ≤ u₂)) ↔
      (v₁ < v₂ ∨ v₁ = v₂ ∧ u₁ ≤ u₂) := by
  rcases lt_trichotomy v₁ v₂ with hv | rfl | hv <;>
    rcases lt_trichotomy u₁ u₂ with hu | rfl | hu <;>
    simp_all [le_of_lt, ne_of_lt, ne_of_gt, not_le_of_gt, not_lt_of_ge]

private theorem clean_lex21Neg_iff {u₁ u₂ v₁ v₂ : ℚ} :
    (v₁ < v₂ ∨ v₁ = v₂ ∧
      (((v₂ < v₁ ∨ v₂ = v₁ ∧ u₁ ≤ u₂) ∧ ¬(v₁ < v₂ ∨ v₁ = v₂ ∧ u₂ ≤ u₁)) ∨
        ((v₂ < v₁ ∨ v₂ = v₁ ∧ u₁ ≤ u₂) ∧ (v₁ < v₂ ∨ v₁ = v₂ ∧ u₂ ≤ u₁)) ∧ u₁ ≤ u₂)) ↔
      (v₁ < v₂ ∨ v₁ = v₂ ∧ u₁ ≤ u₂) := by
  rcases lt_trichotomy v₁ v₂ with hv | rfl | hv <;>
    rcases lt_trichotomy u₁ u₂ with hu | rfl | hu <;>
    simp_all [le_of_lt, ne_of_lt, ne_of_gt, not_le_of_gt, not_lt_of_ge]

private theorem lex21_idem_iff {u₁ u₂ v₁ v₂ : ℚ} :
    (((v₁ < v₂ ∨ v₁ = v₂ ∧ u₁ ≤ u₂) ∧ ¬(v₂ < v₁ ∨ v₂ = v₁ ∧ u₂ ≤ u₁)) ∨
      ((v₁ < v₂ ∨ v₁ = v₂ ∧ u₁ ≤ u₂) ∧ (v₂ < v₁ ∨ v₂ = v₁ ∧ u₂ ≤ u₁)) ∧ u₁ ≤ u₂) ↔
      (v₁ < v₂ ∨ v₁ = v₂ ∧ u₁ ≤ u₂) := by
  rcases lt_trichotomy v₁ v₂ with hv | rfl | hv <;>
    rcases lt_trichotomy u₁ u₂ with hu | rfl | hu <;>
    simp_all [le_of_lt, ne_of_lt, ne_of_gt, not_le_of_gt, not_lt_of_ge]

private theorem ll_subcaseA_le0 {a₁ a₂ b₁ b₂ : ℚ} :
    ((a₁ ≤ a₂ ∧ ¬a₂ ≤ a₁) ∨ (a₁ ≤ a₂ ∧ a₂ ≤ a₁) ∧ b₁ ≤ b₂) ↔
      (a₁ = a₂ ∧ b₁ = b₂ ∨ a₁ < a₂ ∨ a₁ = a₂ ∧ b₁ < b₂) := by
  rcases lt_trichotomy a₁ a₂ with ha | rfl | ha <;>
    rcases lt_trichotomy b₁ b₂ with hb | rfl | hb <;>
    simp_all [le_of_lt, ne_of_lt, ne_of_gt, not_le_of_gt, not_lt_of_ge]

private theorem ll_subcaseA_gt0 {a₁ a₂ b₁ b₂ : ℚ} :
    (((b₁ < b₂ ∨ b₁ = b₂ ∧ a₁ ≤ a₂) ∧ ¬(b₂ < b₁ ∨ b₂ = b₁ ∧ a₂ ≤ a₁)) ∨
      ((b₁ < b₂ ∨ b₁ = b₂ ∧ a₁ ≤ a₂) ∧ (b₂ < b₁ ∨ b₂ = b₁ ∧ a₂ ≤ a₁)) ∧ b₁ ≤ b₂) ↔
      (a₁ = a₂ ∧ b₁ = b₂ ∨ b₁ < b₂ ∨ b₁ = b₂ ∧ a₁ < a₂) := by
  rcases lt_trichotomy b₁ b₂ with hb | rfl | hb <;>
    rcases lt_trichotomy a₁ a₂ with ha | rfl | ha <;>
    simp_all [le_of_lt, ne_of_lt, ne_of_gt, not_le_of_gt, not_lt_of_ge]

private theorem ll_subcaseB_le0 {a₁ a₂ b₁ b₂ : ℚ} :
    (a₁ < a₂ ∨ a₁ = a₂ ∧ (b₁ < b₂ ∨ b₁ = b₂ ∧ a₁ ≤ a₂)) ↔
      (a₁ = a₂ ∧ b₁ = b₂ ∨ a₁ < a₂ ∨ a₁ = a₂ ∧ b₁ < b₂) := by
  rcases lt_trichotomy a₁ a₂ with ha | rfl | ha <;>
    rcases lt_trichotomy b₁ b₂ with hb | rfl | hb <;>
    simp_all [le_of_lt, ne_of_lt, ne_of_gt, not_le_of_gt, not_lt_of_ge]

private theorem ll_subcaseB_gt0_pi2 {a₁ a₂ b₁ b₂ : ℚ} :
    (b₁ < b₂ ∨ b₁ = b₂ ∧ a₁ ≤ a₂) ↔
      (a₁ = a₂ ∧ b₁ = b₂ ∨ b₁ < b₂ ∨ b₁ = b₂ ∧ a₁ < a₂) := by
  rcases lt_trichotomy b₁ b₂ with hb | rfl | hb <;>
    rcases lt_trichotomy a₁ a₂ with ha | rfl | ha <;>
    simp_all [le_of_lt, ne_of_lt, ne_of_gt, not_le_of_gt, not_lt_of_ge]

private theorem ll_subcaseB_gt0_lex21 {a₁ a₂ b₁ b₂ : ℚ} :
    (((b₁ < b₂ ∨ b₁ = b₂ ∧ a₁ ≤ a₂) ∧ ¬(b₂ < b₁ ∨ b₂ = b₁ ∧ a₂ ≤ a₁)) ∨
      ((b₁ < b₂ ∨ b₁ = b₂ ∧ a₁ ≤ a₂) ∧ (b₂ < b₁ ∨ b₂ = b₁ ∧ a₂ ≤ a₁)) ∧ a₁ ≤ a₂) ↔
      (a₁ = a₂ ∧ b₁ = b₂ ∨ b₁ < b₂ ∨ b₁ = b₂ ∧ a₁ < a₂) := by
  rcases lt_trichotomy b₁ b₂ with hb | rfl | hb <;>
    rcases lt_trichotomy a₁ a₂ with ha | rfl | ha <;>
    simp_all [le_of_lt, ne_of_lt, ne_of_gt, not_le_of_gt, not_lt_of_ge]

private theorem orderIso_mem_pol {L : Language.{0, 0}} [L.IsRelational] [L.Structure ℚ]
    [htemp : IsTemporalStructure L] (α : ℚ ≃o ℚ) :
    IsStructurePolymorphism L (fun a : Fin 1 → ℚ => α (a 0)) := by
  rw [isStructurePolymorphism_iff_forall_rel]
  intro k r rows hrows
  have hinv := (isTemporalRelation_iff_orderInvariant {x : Fin k → ℚ | Structure.RelMap r x}).mp
    (htemp.definable_rel r)
  exact hinv (fun i j => α.le_iff_le.symm) (hrows 0)

private theorem binary_comp_mem_pol {L : Language.{0, 0}} [L.IsRelational] [L.Structure ℚ]
    {h u v : (Fin 2 → ℚ) → ℚ}
    (hh : IsStructurePolymorphism L h) (hu : IsStructurePolymorphism L u)
    (hv : IsStructurePolymorphism L v) :
    IsStructurePolymorphism L (fun a : Fin 2 → ℚ => h ![u a, v a]) := by
  rw [isStructurePolymorphism_iff_forall_rel] at hh hu hv ⊢
  intro k r rows hrows
  have hu' := hu r rows hrows
  have hv' := hv r rows hrows
  let rows2 : Fin 2 → Fin k → ℚ := ![fun i => u (fun j => rows j i), fun i => v (fun j => rows j i)]
  have h2 := hh r rows2 (fun j => by fin_cases j <;> assumption)
  have heq : (fun i => h (fun j => rows2 j i)) =
      (fun i => h ![u (fun j => rows j i), v (fun j => rows j i)]) :=
    funext fun i => congrArg h (funext fun j => by fin_cases j <;> rfl)
  exact heq ▸ h2

private theorem binary_precomp_iso_mem_pol {L : Language.{0, 0}} [L.IsRelational] [L.Structure ℚ]
    [IsTemporalStructure L] {g : (Fin 2 → ℚ) → ℚ}
    (hg : IsStructurePolymorphism L g) (α β : ℚ ≃o ℚ) :
    IsStructurePolymorphism L (fun a : Fin 2 → ℚ => g ![α (a 0), β (a 1)]) := by
  have hα : IsStructurePolymorphism L (fun a : Fin 2 → ℚ => α (a 0)) := by
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r rows hrows
    exact (isStructurePolymorphism_iff_forall_rel.mp (orderIso_mem_pol α)) r
      (fun _ => rows 0) (fun _ => hrows 0)
  have hβ : IsStructurePolymorphism L (fun a : Fin 2 → ℚ => β (a 1)) := by
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r rows hrows
    exact (isStructurePolymorphism_iff_forall_rel.mp (orderIso_mem_pol β)) r
      (fun _ => rows 1) (fun _ => hrows 1)
  exact binary_comp_mem_pol hg hα hβ

private theorem swap_binary_mem_pol {L : Language.{0, 0}} [L.IsRelational] [L.Structure ℚ]
    {g : (Fin 2 → ℚ) → ℚ} (hg : IsStructurePolymorphism L g) :
    IsStructurePolymorphism L (fun a : Fin 2 → ℚ => g ![a 1, a 0]) := by
  rw [isStructurePolymorphism_iff_forall_rel] at hg ⊢
  intro k r rows hrows
  let rows' : Fin 2 → Fin k → ℚ := ![rows 1, rows 0]
  have h := hg r rows' (fun j => by fin_cases j <;> [exact hrows 1; exact hrows 0])
  have heq : (fun i => g (fun j => rows' j i)) = (fun i => g ![rows 1 i, rows 0 i]) :=
    funext fun i => congrArg g (funext fun j => by fin_cases j <;> rfl)
  exact heq ▸ h

/-- Core positive-dip binary lemma: if `(L, ℚ)` pp-defines `<` and admits a binary polymorphism `g`
with `g ![0, 2] ≤ g ![1, 1]` and `g ![2, 0] ≤ g ![1, 1]`, then `(L, ℚ)` is preserved by `opPp` or
`opLl`. -/
private theorem binary_dip_implies_opPp_or_opLl {L : Language.{0, 0}}
    [L.IsRelational] [L.Structure ℚ] [htemp : IsTemporalStructure L]
    (hlt_pp : IsPPDefinable L ℚ relLt)
    {g : (Fin 2 → ℚ) → ℚ} (hg : IsStructurePolymorphism L g)
    (hdip1 : g ![0, 2] ≤ g ![1, 1]) (hdip2 : g ![2, 0] ≤ g ![1, 1]) :
    IsStructurePolymorphism L opPp ∨ IsStructurePolymorphism L opLl := by
  classical
  have hglt : IsPolymorphism g relLt := hlt_pp.isPolymorphism (by omega) hg
  have hlt_mon : ∀ {a₁ a₂ b₁ b₂ : ℚ}, a₁ < a₂ → b₁ < b₂ → g ![a₁, b₁] < g ![a₂, b₂] := by
    intro a₁ a₂ b₁ b₂ ha hb
    let rows : Fin 2 → Fin 2 → ℚ := ![![a₁, a₂], ![b₁, b₂] ]
    have h := hglt rows (fun j => by fin_cases j <;> assumption)
    change g (fun j => rows j 0) < g (fun j => rows j 1) at h
    have h0 : (fun j : Fin 2 => rows j 0) = ![a₁, b₁] := by ext j; fin_cases j <;> rfl
    have h1 : (fun j : Fin 2 => rows j 1) = ![a₂, b₂] := by ext j; fin_cases j <;> rfl
    rwa [h0, h1] at h
  -- Define strictly increasing sequences in `L = (-∞, 0)` and `H = (1, 2)`.
  let uL : ℕ → ℚ := fun n => -(1 / ((n + 1 : ℕ) : ℚ))
  let uH : ℕ → ℚ := fun n => 2 - 1 / ((n + 2 : ℕ) : ℚ)
  have huL_mono : StrictMono uL := fun i j hij => by
    dsimp [uL]; rw [neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 1)
  have huH_mono : StrictMono uH := fun i j hij => by
    dsimp [uH]; linarith [one_div_lt_one_div_of_lt (show (0 : ℚ) < ((i + 2 : ℕ) : ℚ) by positivity)
      (show ((i + 2 : ℕ) : ℚ) < ((j + 2 : ℕ) : ℚ) by exact_mod_cast Nat.add_lt_add_right hij 2)]
  have huL_lt0 : ∀ n, uL n < 0 := fun n => by dsimp [uL]; rw [neg_lt_zero]; positivity
  have huH_bounds : ∀ n, 1 < uH n ∧ uH n < 2 := fun n => by
    dsimp [uH]
    have h1 : (1 : ℚ) / ((n + 2 : ℕ) : ℚ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < n + 2 by omega)
    have h2 : (0 : ℚ) < 1 / ((n + 2 : ℕ) : ℚ) := by positivity
    exact ⟨by linarith, by linarith⟩
  -- For every `N`, produce a `(T1, T3, swapped)` triple with `T3.isSecondDom = true` realizing
  -- `N × N` grids in `(L ∪ H) × H`!
  let GoodGrid (sw : Bool) (T1 T3 : GridType) (N : ℕ) : Prop :=
    let gs : (Fin 2 → ℚ) → ℚ := if sw then (fun a => g ![a 1, a 0]) else g
    T3.isSecondDom = true ∧
    ∃ (xL xH yH : Fin N → ℚ),
      StrictMono xL ∧ StrictMono xH ∧ StrictMono yH ∧
      (∀ i j, xL i < xH j) ∧
      (∀ i₁ i₂ j₁ j₂, gs ![xL i₁, yH j₁] < gs ![xH i₂, yH j₂]) ∧
      (∀ i₁ i₂ j₁ j₂, gs ![xL i₁, yH j₁] ≤ gs ![xL i₂, yH j₂] ↔
        T1.Le (xL i₁) (yH j₁) (xL i₂) (yH j₂)) ∧
      (∀ i₁ i₂ j₁ j₂, gs ![xH i₁, yH j₁] ≤ gs ![xH i₂, yH j₂] ↔
        T3.Le (xH i₁) (yH j₁) (xH i₂) (yH j₂))
  have hex_grid : ∀ N : ℕ, ∃ p : Bool × GridType × GridType, GoodGrid p.1 p.2.1 p.2.2 N := by
    intro N
    obtain ⟨M1, hM1⟩ := finRamsey_of_finite (α := Fin 3 × Fin 3 × Fin 3) (N + 3)
    let K := max N M1
    obtain ⟨M2, hM2⟩ := finRamsey_of_finite (α := Fin 3 × Fin 3 × Fin 3) (K + 3)
    let vH : Fin M2 → ℚ := fun j => uH j.val
    have hvH : StrictMono vH := fun i j hij => huH_mono hij
    obtain ⟨T3raw, A, B, hA_m, hB_m, hA_r, hB_r, hAB⟩ :=
      product_ramsey_lt_preserving_on hglt huH_mono vH hvH hM2
    have hA_b : ∀ i, 1 < A i ∧ A i < 2 := fun i => by
      obtain ⟨n, hn⟩ := hA_r i; exact hn ▸ huH_bounds n
    have hB_b : ∀ j, 1 < B j ∧ B j < 2 := fun j => by
      obtain ⟨j', hj'⟩ := hB_r j; exact hj' ▸ huH_bounds j'.val
    by_cases hdom : T3raw.isSecondDom = true
    · -- No swap needed! `B` has length `K ≥ M1`.
      let vB : Fin M1 → ℚ := fun j => B ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right N M1)⟩
      have hvB : StrictMono vB := fun i j hij => hB_m hij
      obtain ⟨T1, xL, yH, hxL_m, hyH_m, hxL_r, hyH_r, hxLyH⟩ :=
        product_ramsey_lt_preserving_on hglt huL_mono vB hvB hM1
      let xH : Fin N → ℚ := fun i => A ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left N M1)⟩
      refine ⟨(false, T1, T3raw), hdom, xL, xH, yH, hxL_m, fun i j hij => hA_m hij, hyH_m, ?_, ?_,
        hxLyH, ?_⟩
      · intro i j
        obtain ⟨n, hn⟩ := hxL_r i
        have h1 := hn ▸ huL_lt0 n
        have h2 := (hA_b ⟨j.val, lt_of_lt_of_le j.isLt (le_max_left N M1)⟩).1
        linarith
      · intro i₁ i₂ j₁ j₂
        obtain ⟨n1, hn1⟩ := hxL_r i₁
        obtain ⟨m1, hm1⟩ := hyH_r j₁
        obtain ⟨m2, hm2⟩ := hyH_r j₂
        have hlt_L : g ![xL i₁, yH j₁] < g ![0, 2] :=
          hlt_mon (hn1 ▸ huL_lt0 n1) (hm1 ▸ (hB_b ⟨m1.val, _⟩).2)
        have hgt_H : g ![1, 1] < g ![xH i₂, yH j₂] :=
          hlt_mon (hA_b ⟨i₂.val, _⟩).1 (hm2 ▸ (hB_b ⟨m2.val, _⟩).1)
        exact lt_of_lt_of_le hlt_L hdip1 |>.trans hgt_H
      · intro i₁ i₂ j₁ j₂
        obtain ⟨m1, hm1⟩ := hyH_r j₁
        obtain ⟨m2, hm2⟩ := hyH_r j₂
        have heq1 : yH j₁ = B ⟨m1.val, lt_of_lt_of_le m1.isLt (le_max_right N M1)⟩ := hm1.symm
        have heq2 : yH j₂ = B ⟨m2.val, lt_of_lt_of_le m2.isLt (le_max_right N M1)⟩ := hm2.symm
        rw [heq1, heq2]
        exact hAB ⟨i₁.val, _⟩ ⟨i₂.val, _⟩ ⟨m1.val, _⟩ ⟨m2.val, _⟩
    · -- Swap arguments of `g`!
      have hdom_f : T3raw.isSecondDom = false := Bool.eq_false_iff.mpr hdom
      have hsw_dom : T3raw.swap.isSecondDom = true := T3raw.isSecondDom_swap hdom_f
      let gs : (Fin 2 → ℚ) → ℚ := fun a => g ![a 1, a 0]
      have hgslt : IsPolymorphism gs relLt := fun rows hrows => by
        change g ![rows 1 0, rows 0 0] < g ![rows 1 1, rows 0 1]
        exact hlt_mon (hrows 1) (hrows 0)
      let vA : Fin M1 → ℚ := fun j => A ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right N M1)⟩
      have hvA : StrictMono vA := fun i j hij => hA_m hij
      obtain ⟨T1, xL, yH, hxL_m, hyH_m, hxL_r, hyH_r, hxLyH⟩ :=
        product_ramsey_lt_preserving_on hgslt huL_mono vA hvA hM1
      let xH : Fin N → ℚ := fun i => B ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left N M1)⟩
      refine ⟨(true, T1, T3raw.swap), hsw_dom, xL, xH, yH, hxL_m, fun i j hij => hB_m hij, hyH_m,
        ?_, ?_, hxLyH, ?_⟩
      · intro i j
        obtain ⟨n, hn⟩ := hxL_r i
        have h1 := hn ▸ huL_lt0 n
        have h2 := (hB_b ⟨j.val, lt_of_lt_of_le j.isLt (le_max_left N M1)⟩).1
        linarith
      · intro i₁ i₂ j₁ j₂
        obtain ⟨n1, hn1⟩ := hxL_r i₁
        obtain ⟨m1, hm1⟩ := hyH_r j₁
        obtain ⟨m2, hm2⟩ := hyH_r j₂
        change g ![yH j₁, xL i₁] < g ![yH j₂, xH i₂]
        have hlt_L : g ![yH j₁, xL i₁] < g ![2, 0] :=
          hlt_mon (hm1 ▸ (hA_b ⟨m1.val, _⟩).2) (hn1 ▸ huL_lt0 n1)
        have hgt_H : g ![1, 1] < g ![yH j₂, xH i₂] :=
          hlt_mon (hm2 ▸ (hA_b ⟨m2.val, _⟩).1) (hB_b ⟨i₂.val, _⟩).1
        exact lt_of_lt_of_le hlt_L hdip2 |>.trans hgt_H
      · intro i₁ i₂ j₁ j₂
        obtain ⟨m1, hm1⟩ := hyH_r j₁
        obtain ⟨m2, hm2⟩ := hyH_r j₂
        have heq1 : yH j₁ = A ⟨m1.val, lt_of_lt_of_le m1.isLt (le_max_right N M1)⟩ := hm1.symm
        have heq2 : yH j₂ = A ⟨m2.val, lt_of_lt_of_le m2.isLt (le_max_right N M1)⟩ := hm2.symm
        change g ![yH j₁, xH i₁] ≤ g ![yH j₂, xH i₂] ↔ _
        rw [heq1, heq2, GridType.le_swap_iff]
        exact hAB ⟨m1.val, _⟩ ⟨m2.val, _⟩ ⟨i₁.val, _⟩ ⟨i₂.val, _⟩
  choose pick hpick using hex_grid
  obtain ⟨⟨sw, T1, T3⟩, hinf⟩ := Finite.exists_infinite_fiber pick
  let gs : (Fin 2 → ℚ) → ℚ := if sw then (fun a => g ![a 1, a 0]) else g
  have hgs_pol : IsStructurePolymorphism L gs := by
    cases sw
    · exact hg
    · exact swap_binary_mem_pol hg
  have hGood_all : ∀ N : ℕ, GoodGrid sw T1 T3 N := fun N => by
    have hinfS : (pick ⁻¹' {(sw, T1, T3)}).Infinite := Set.infinite_coe_iff.mp hinf
    have ⟨M, hM_eq, hMN⟩ : ∃ M, pick M = (sw, T1, T3) ∧ N < M := by
      by_contra! hle
      exact hinfS ((Set.finite_le_nat N).subset fun m hm => hle m hm)
    have hG := hpick M
    rw [hM_eq] at hG
    obtain ⟨hdom, xL, xH, yH, hxL, hxH, hyH, hLH, hsep, h1, h3⟩ := hG
    refine ⟨hdom, fun i => xL ⟨i.val, lt_trans i.isLt hMN⟩,
      fun i => xH ⟨i.val, lt_trans i.isLt hMN⟩,
      fun j => yH ⟨j.val, lt_trans j.isLt hMN⟩, fun i j h => hxL h, fun i j h => hxH h,
      fun i j h => hyH h, fun i j => hLH _ _, fun i₁ i₂ j₁ j₂ => hsep _ _ _ _,
      fun i₁ i₂ j₁ j₂ => h1 _ _ _ _, fun i₁ i₂ j₁ j₂ => h3 _ _ _ _⟩
  have hT3_dom : T3.isSecondDom = true := (hGood_all 0).1
  -- Step builder on any finite `Fin k` tuple `(u, v)` and cut `c`:
  have hstep_poly : ∀ {k : ℕ} (a b : Fin k → ℚ) (c : ℚ) {U V : (Fin 2 → ℚ) → ℚ},
      IsStructurePolymorphism L U → IsStructurePolymorphism L V →
      ∃ W : (Fin 2 → ℚ) → ℚ, IsStructurePolymorphism L W ∧
        ∀ i j : Fin k,
          W ![a i, b i] ≤ W ![a j, b j] ↔
            StepOrder T1 T3 c (U ![a i, b i]) (V ![a i, b i]) (U ![a j, b j]) (V ![a j, b j]) := by
    intro k a b c U V hU hV
    let u : Fin k → ℚ := fun i => U ![a i, b i]
    let v : Fin k → ℚ := fun i => V ![a i, b i]
    let SL : Finset ℚ := (Finset.univ.image u).filter fun q => q ≤ c
    let SH : Finset ℚ := (Finset.univ.image u).filter fun q => c < q
    let SY : Finset ℚ := Finset.univ.image v
    let N := max (max SL.card SH.card) SY.card
    obtain ⟨_, xL, xH, yH, hxL_m, hxH_m, hyH_m, hLH, hsep, h1, h3⟩ := hGood_all N
    let eL : Fin SL.card ≃o SL := SL.orderIsoOfFin rfl
    let eH : Fin SH.card ≃o SH := SH.orderIsoOfFin rfl
    let eY : Fin SY.card ≃o SY := SY.orderIsoOfFin rfl
    -- Build `srcX, dstX : Fin (SL.card + SH.card) → ℚ` strictly increasing!
    let srcX : Fin (SL.card + SH.card) → ℚ := fun idx =>
      if h : idx.val < SL.card then (eL ⟨idx.val, h⟩).val
      else (eH ⟨idx.val - SL.card, by omega⟩).val
    let dstX : Fin (SL.card + SH.card) → ℚ := fun idx =>
      if h : idx.val < SL.card then
        xL ⟨idx.val, lt_of_lt_of_le h ((le_max_left _ _).trans (le_max_left _ _))⟩
      else
        xH ⟨idx.val - SL.card,
          lt_of_lt_of_le (by omega) ((le_max_right _ _).trans (le_max_left _ _))⟩
    have hsrcX : StrictMono srcX := fun p q hpq => by
      dsimp only [srcX]
      split_ifs with hp hq hq
      · exact eL.strictMono (show (⟨p.val, hp⟩ : Fin SL.card) < ⟨q.val, hq⟩ from hpq)
      · have h1' := (Finset.mem_filter.mp (eL ⟨p.val, hp⟩).property).2
        have h2' := (Finset.mem_filter.mp (eH ⟨q.val - SL.card, by omega⟩).property).2
        exact lt_of_le_of_lt h1' h2'
      · omega
      · exact eH.strictMono (show (⟨p.val - SL.card, _⟩ : Fin SH.card) < ⟨q.val - SL.card, _⟩ by
          change p.val - SL.card < q.val - SL.card; omega)
    have hdstX : StrictMono dstX := fun p q hpq => by
      dsimp only [dstX]
      split_ifs with hp hq hq
      · exact hxL_m hpq
      · exact hLH _ _
      · omega
      · exact hxH_m (by change p.val - SL.card < q.val - SL.card; omega)
    let srcY : Fin SY.card → ℚ := fun idx => (eY idx).val
    let dstY : Fin SY.card → ℚ :=
      fun idx => yH ⟨idx.val, lt_of_lt_of_le idx.isLt (le_max_right _ _)⟩
    have hsrcY : StrictMono srcY := fun p q hpq => eY.strictMono hpq
    have hdstY : StrictMono dstY := fun p q hpq => hyH_m hpq
    obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating srcX dstX hsrcX hdstX
    obtain ⟨β, hβ⟩ := exists_rat_orderIso_interpolating srcY dstY hsrcY hdstY
    let W : (Fin 2 → ℚ) → ℚ := fun p => gs ![α (U p), β (V p)]
    have hW_pol : IsStructurePolymorphism L W := by
      have h := binary_comp_mem_pol (h := fun q => gs ![α (q 0), β (q 1)])
        (binary_precomp_iso_mem_pol hgs_pol α β) hU hV
      simpa [W] using h
    have hα_L : ∀ i : Fin k, u i ≤ c →
        ∃ idx : Fin N, α (u i) = xL idx := fun i hi => by
      have hmem : u i ∈ SL :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ i), hi⟩
      let idx := eL.symm ⟨u i, hmem⟩
      let jdx : Fin N :=
        ⟨idx.val, lt_of_lt_of_le idx.isLt ((le_max_left _ _).trans (le_max_left _ _))⟩
      refine ⟨jdx, ?_⟩
      have h1' := hα ⟨idx.val, by omega⟩
      have hsrc : srcX ⟨idx.val, by omega⟩ = u i := by
        dsimp only [srcX]; simp only [idx.isLt, ↓reduceDIte]
        exact congrArg Subtype.val (eL.apply_symm_apply ⟨u i, hmem⟩)
      have hdst : dstX ⟨idx.val, by omega⟩ = xL jdx := by
        dsimp only [dstX, jdx]; simp only [idx.isLt, ↓reduceDIte]
      rw [hsrc, hdst] at h1'; exact h1'
    have hα_H : ∀ i : Fin k, c < u i →
        ∃ idx : Fin N, α (u i) = xH idx := fun i hi => by
      have hmem : u i ∈ SH :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ i), hi⟩
      let idx := eH.symm ⟨u i, hmem⟩
      let jdx : Fin N :=
        ⟨idx.val, lt_of_lt_of_le idx.isLt ((le_max_right _ _).trans (le_max_left _ _))⟩
      refine ⟨jdx, ?_⟩
      have h1' := hα ⟨SL.card + idx.val, by omega⟩
      have hnot : ¬(SL.card + idx.val < SL.card) := by omega
      have hsrc : srcX ⟨SL.card + idx.val, by omega⟩ = u i := by
        dsimp only [srcX]; simp only [hnot, ↓reduceDIte]
        have hsub : (⟨SL.card + idx.val - SL.card, by omega⟩ : Fin SH.card) = idx :=
          Fin.ext (by dsimp; omega)
        rw [hsub]; exact congrArg Subtype.val (eH.apply_symm_apply ⟨u i, hmem⟩)
      have hdst : dstX ⟨SL.card + idx.val, by omega⟩ = xH jdx := by
        dsimp only [dstX, jdx]; simp only [hnot, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [hsrc, hdst] at h1'; exact h1'
    have hβ_Y : ∀ i : Fin k, ∃ idx : Fin N, β (v i) = yH idx := fun i => by
      have hmem : v i ∈ SY := Finset.mem_image_of_mem v (Finset.mem_univ i)
      let idx := eY.symm ⟨v i, hmem⟩
      refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt (le_max_right _ _)⟩, ?_⟩
      have h1' := hβ idx
      have hsrc : srcY idx = v i := congrArg Subtype.val (eY.apply_symm_apply ⟨v i, hmem⟩)
      rw [hsrc] at h1'; exact h1'
    have hLe_iso : ∀ (t : GridType) (p q : Fin k),
        t.Le (α (u p)) (β (v p)) (α (u q)) (β (v q)) ↔ t.Le (u p) (v p) (u q) (v q) := by
      intro t p q
      cases t <;> simp [GridType.le_lex12, GridType.le_lex12Neg, GridType.le_lex21,
        GridType.le_lex21Neg, α.le_iff_le, α.lt_iff_lt, α.injective.eq_iff,
        β.le_iff_le, β.lt_iff_lt, β.injective.eq_iff]
    refine ⟨W, hW_pol, fun i j => ?_⟩
    obtain ⟨yi, hyi⟩ := hβ_Y i
    obtain ⟨yj, hyj⟩ := hβ_Y j
    change gs ![α (u i), β (v i)] ≤ gs ![α (u j), β (v j)] ↔
      StepOrder T1 T3 c (u i) (v i) (u j) (v j)
    by_cases hi : u i ≤ c <;> by_cases hj : u j ≤ c
    · obtain ⟨xi, hxi⟩ := hα_L i hi
      obtain ⟨xj, hxj⟩ := hα_L j hj
      rw [hxi, hxj, hyi, hyj, h1, ← hxi, ← hxj, ← hyi, ← hyj, hLe_iso]
      simp [StepOrder, hi, hj, not_lt.mpr hi, not_lt.mpr hj]
    · rw [not_le] at hj
      obtain ⟨xi, hxi⟩ := hα_L i hi
      obtain ⟨xj, hxj⟩ := hα_H j hj
      rw [hxi, hxj, hyi, hyj]
      exact iff_of_true (hsep xi xj yi yj).le (Or.inl ⟨hi, hj⟩)
    · rw [not_le] at hi
      obtain ⟨xi, hxi⟩ := hα_H i hi
      obtain ⟨xj, hxj⟩ := hα_L j hj
      rw [hxi, hxj, hyi, hyj]
      exact iff_of_false (not_le.mpr (hsep xj xi yj yi))
        (by simp [StepOrder, hi.not_ge, hj.not_gt])
    · rw [not_le] at hi hj
      obtain ⟨xi, hxi⟩ := hα_H i hi
      obtain ⟨xj, hxj⟩ := hα_H j hj
      rw [hxi, hxj, hyi, hyj, h3, ← hxi, ← hxj, ← hyi, ← hyj, hLe_iso]
      simp [StepOrder, hi, hj, hi.not_ge, hj.not_ge]
  -- Clean step `h_both` (3 applications of `hstep_poly`): flips `lex12Neg -> lex12` and
  -- `lex21Neg -> lex21` while preserving `pi1`, `pi2`, `lex12`, `lex21`!
  let T1c : GridType := match T1 with
    | .lex12Neg => .lex12 | .lex21Neg => .lex21 | t => t
  let T3c : GridType := match T3 with
    | .lex21Neg => .lex21 | t => t
  have hclean_step : ∀ {k : ℕ} (a b : Fin k → ℚ) (c : ℚ) {U V : (Fin 2 → ℚ) → ℚ},
      IsStructurePolymorphism L U → IsStructurePolymorphism L V →
      ∃ W : (Fin 2 → ℚ) → ℚ, IsStructurePolymorphism L W ∧
        ∀ i j : Fin k,
          W ![a i, b i] ≤ W ![a j, b j] ↔
            StepOrder T1c T3c c (U ![a i, b i]) (V ![a i, b i])
              (U ![a j, b j]) (V ![a j, b j]) := by
    intro k a b c U V hU hV
    obtain ⟨U1, hU1, hU1_ord⟩ := hstep_poly a b c hU hV
    obtain ⟨U2, hU2, hU2_ord⟩ := hstep_poly a b c hU hU1
    -- Pick a separator `sep` strictly between all `u i ≤ c` and all `c < u j` in `U2`!
    let S_low : Finset (Fin k) := Finset.univ.filter fun i => U ![a i, b i] ≤ c
    let sep : ℚ :=
      if h : S_low.Nonempty then
        (S_low.image fun i => U2 ![a i, b i]).max' (h.image _)
      else
        if hk : 0 < k then
          (Finset.univ.image fun i : Fin k => U2 ![a i, b i]).min'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩ |>.image _) - 1
        else 0
    have hsep_iff : ∀ i : Fin k, U2 ![a i, b i] ≤ sep ↔ U ![a i, b i] ≤ c := fun i => by
      by_cases hne : S_low.Nonempty
      · simp only [sep, hne, ↓reduceDIte]
        constructor
        · intro hle
          by_contra hgt
          rw [not_le] at hgt
          obtain ⟨im, him_S, him_eq⟩ := Finset.mem_image.mp
            (Finset.max'_mem (S_low.image fun j => U2 ![a j, b j])
              (Finset.Nonempty.image hne _))
          have himc : U ![a im, b im] ≤ c := (Finset.mem_filter.mp him_S).2
          have hlt_m : U2 ![a im, b im] < U2 ![a i, b i] := by
            rw [lt_iff_le_not_ge, hU2_ord, hU2_ord]
            exact ⟨Or.inl ⟨himc, hgt⟩, by simp [StepOrder, himc.not_gt, hgt.not_ge]⟩
          linarith
        · intro hi
          exact Finset.le_max' (S_low.image fun j => U2 ![a j, b j]) (U2 ![a i, b i])
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      · have hi_not : ¬U ![a i, b i] ≤ c := fun hi =>
          hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.isLt
        simp only [sep, hne, hk, ↓reduceDIte]
        have hmin_le :
            (Finset.univ.image fun j : Fin k => U2 ![a j, b j]).min' _ ≤ U2 ![a i, b i] :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        exact iff_of_false (by linarith) hi_not
    obtain ⟨W, hW, hW_ord⟩ := hstep_poly a b sep hU2 hV
    refine ⟨W, hW, fun i j => ?_⟩
    rw [hW_ord]
    set ui := U ![a i, b i]; set uj := U ![a j, b j]
    set vi := V ![a i, b i]; set vj := V ![a j, b j]
    by_cases hi : ui ≤ c <;> by_cases hj : uj ≤ c
    · have hi2 : U2 ![a i, b i] ≤ sep := (hsep_iff i).mpr hi
      have hj2 : U2 ![a j, b j] ≤ sep := (hsep_iff j).mpr hj
      simp only [StepOrder, hi, hj, hi2, hj2, not_lt.mpr hi, not_lt.mpr hj,
        not_lt.mpr hi2, not_lt.mpr hj2, and_false, false_and, false_or, or_false, true_and]
      have h1le : U1 ![a i, b i] ≤ U1 ![a j, b j] ↔ T1.Le ui vi uj vj := by
        rw [hU1_ord]; simp [StepOrder, hi, hj, not_lt.mpr hi, not_lt.mpr hj, ui, uj, vi, vj]
      have h1ge : U1 ![a j, b j] ≤ U1 ![a i, b i] ↔ T1.Le uj vj ui vi := by
        rw [hU1_ord]; simp [StepOrder, hi, hj, not_lt.mpr hi, not_lt.mpr hj, ui, uj, vi, vj]
      have h2le : U2 ![a i, b i] ≤ U2 ![a j, b j] ↔
          T1.Le ui (U1 ![a i, b i]) uj (U1 ![a j, b j]) := by
        rw [hU2_ord]; simp [StepOrder, hi, hj, not_lt.mpr hi, not_lt.mpr hj, ui, uj]
      have h2ge : U2 ![a j, b j] ≤ U2 ![a i, b i] ↔
          T1.Le uj (U1 ![a j, b j]) ui (U1 ![a i, b i]) := by
        rw [hU2_ord]; simp [StepOrder, hi, hj, not_lt.mpr hi, not_lt.mpr hj, ui, uj]
      cases T1 with
      | pi1 =>
        simp only [T1c, GridType.le_pi1] at h2le ⊢; exact h2le
      | lex12 =>
        simp only [T1c, GridType.le_lex12] at h1le h1ge h2le h2ge ⊢
        rw [lt_iff_le_not_ge, le_antisymm_iff, h2le, h2ge, h1le, h1ge]; exact clean_lex12_iff
      | lex12Neg =>
        simp only [T1c, GridType.le_lex12, GridType.le_lex12Neg] at h1le h1ge h2le h2ge ⊢
        rw [lt_iff_le_not_ge, le_antisymm_iff, h2le, h2ge, h1le, h1ge]; exact clean_lex12Neg_iff
      | pi2 =>
        simp only [T1c, GridType.le_pi2]
      | lex21 =>
        simp only [T1c, GridType.le_lex21] at h1le h1ge h2le h2ge ⊢
        rw [h2le, lt_iff_le_not_ge (a := U1 ![a i, b i]),
          le_antisymm_iff (a := U1 ![a i, b i]), h1le, h1ge]
        exact clean_lex21_iff
      | lex21Neg =>
        simp only [T1c, GridType.le_lex21, GridType.le_lex21Neg] at h1le h1ge h2le h2ge ⊢
        rw [h2ge, lt_iff_le_not_ge (a := U1 ![a j, b j]),
          le_antisymm_iff (a := U1 ![a j, b j]), h1le, h1ge]
        exact clean_lex21Neg_iff
    · rw [not_le] at hj
      have hi2 : U2 ![a i, b i] ≤ sep := (hsep_iff i).mpr hi
      have hj2 : sep < U2 ![a j, b j] := not_le.mp (mt (hsep_iff j).mp hj.not_ge)
      exact iff_of_true (Or.inl ⟨hi2, hj2⟩) (Or.inl ⟨hi, hj⟩)
    · rw [not_le] at hi
      have hi2 : sep < U2 ![a i, b i] := not_le.mp (mt (hsep_iff i).mp hi.not_ge)
      have hj2 : U2 ![a j, b j] ≤ sep := (hsep_iff j).mpr hj
      exact iff_of_false (by simp [StepOrder, hi2.not_ge, hj2.not_gt])
        (by simp [StepOrder, hi.not_ge, hj.not_gt])
    · rw [not_le] at hi hj
      have hi2 : sep < U2 ![a i, b i] := not_le.mp (mt (hsep_iff i).mp hi.not_ge)
      have hj2 : sep < U2 ![a j, b j] := not_le.mp (mt (hsep_iff j).mp hj.not_ge)
      simp only [StepOrder, hi, hj, hi2, hj2, hi.not_ge, hj.not_ge, hi2.not_ge, hj2.not_ge,
        and_false, false_and, false_or, true_and]
      have h1le : U1 ![a i, b i] ≤ U1 ![a j, b j] ↔ T3.Le ui vi uj vj := by
        rw [hU1_ord]; simp [StepOrder, hi, hj, hi.not_ge, hj.not_ge, ui, uj, vi, vj]
      have h1ge : U1 ![a j, b j] ≤ U1 ![a i, b i] ↔ T3.Le uj vj ui vi := by
        rw [hU1_ord]; simp [StepOrder, hi, hj, hi.not_ge, hj.not_ge, ui, uj, vi, vj]
      have h2le : U2 ![a i, b i] ≤ U2 ![a j, b j] ↔
          T3.Le ui (U1 ![a i, b i]) uj (U1 ![a j, b j]) := by
        rw [hU2_ord]; simp [StepOrder, hi, hj, hi.not_ge, hj.not_ge, ui, uj]
      have h2ge : U2 ![a j, b j] ≤ U2 ![a i, b i] ↔
          T3.Le uj (U1 ![a j, b j]) ui (U1 ![a i, b i]) := by
        rw [hU2_ord]; simp [StepOrder, hi, hj, hi.not_ge, hj.not_ge, ui, uj]
      cases T3 <;> simp at hT3_dom
      · exact Iff.rfl
      · simp only [T3c, GridType.le_lex21] at h1le h1ge h2le h2ge ⊢
        rw [h2le, lt_iff_le_not_ge (a := U1 ![a i, b i]),
          le_antisymm_iff (a := U1 ![a i, b i]), h1le, h1ge]
        exact clean_lex21_iff
      · simp only [T3c, GridType.le_lex21, GridType.le_lex21Neg] at h1le h1ge h2le h2ge ⊢
        rw [h2ge, lt_iff_le_not_ge (a := U1 ![a j, b j]),
          le_antisymm_iff (a := U1 ![a j, b j]), h1le, h1ge]
        exact clean_lex21Neg_iff
  -- Helper: cascading `hclean_step` over a sorted descending list of cuts `cs`!
  -- folding `hclean_step` from largest cut down to smallest cut produces `W` with:
  --   - if `T1c = .pi1`: `W` has `StepOrder .pi1 T3c cmax`
  --   - if `T1c ≠ .pi1` (so `T1c ∈ {.lex12, .pi2, .lex21}`): `W` has `StepOrder .lex12 T3c cmax`!
  -- Cascade `hclean_step` over all distinct values of `U` that are `≤ cmax` (in decreasing order)
  -- to obtain `StepOrder (if T1c = .pi1 then .pi1 else .lex12) T3c cmax`.
  have hT1c_clean : T1c = .pi1 ∨ T1c = .lex12 ∨ T1c = .pi2 ∨ T1c = .lex21 := by
    cases T1 <;> simp [T1c]
  have hT3c_clean : T3c = .pi2 ∨ T3c = .lex21 := by
    cases T3 <;> simp at hT3_dom <;> simp [T3c]
  have hcascade : ∀ {k : ℕ} (a b : Fin k → ℚ) {U V : (Fin 2 → ℚ) → ℚ}
      (hU : IsStructurePolymorphism L U) (hV : IsStructurePolymorphism L V) (cmax : ℚ),
      ∃ W : (Fin 2 → ℚ) → ℚ, IsStructurePolymorphism L W ∧
        ∀ i j : Fin k,
          W ![a i, b i] ≤ W ![a j, b j] ↔
            StepOrder (if T1c = .pi1 then .pi1 else .lex12) T3c cmax
              (U ![a i, b i]) (V ![a i, b i]) (U ![a j, b j]) (V ![a j, b j]) := by
    intro k a b U V hU hV cmax
    let u : Fin k → ℚ := fun i => U ![a i, b i]
    let v : Fin k → ℚ := fun i => V ![a i, b i]
    let CascOrd (cs : List ℚ) (u₁ v₁ u₂ v₂ : ℚ) : Prop :=
      (u₁ ≤ cmax ∧ cmax < u₂) ∨
      (cmax < u₁ ∧ cmax < u₂ ∧ T3c.Le u₁ v₁ u₂ v₂) ∨
      (u₁ ≤ cmax ∧ u₂ ≤ cmax ∧
        ((∃ c ∈ cs, u₁ ≤ c ∧ c < u₂) ∨
          (¬(∃ c ∈ cs, u₂ ≤ c ∧ c < u₁) ∧ T1c.Le u₁ v₁ u₂ v₂)))
    have hstep_casc : ∀ (cs : List ℚ),
        (∀ c ∈ cs, c ≤ cmax) →
        (∀ c ∈ cs, ∀ i : Fin k, c < u i → u i ≤ cmax → u i ∈ cs) →
        cs.Pairwise (· < ·) →
        ∃ W : (Fin 2 → ℚ) → ℚ, IsStructurePolymorphism L W ∧
          ∀ i j : Fin k, W ![a i, b i] ≤ W ![a j, b j] ↔ CascOrd cs (u i) (v i) (u j) (v j) := by
      intro cs
      induction cs with
      | nil =>
        intro _ _ _
        obtain ⟨W, hW, hW_ord⟩ := hclean_step a b cmax hU hV
        refine ⟨W, hW, fun i j => (hW_ord i j).trans ?_⟩
        simp only [StepOrder, CascOrd, List.not_mem_nil, false_and, exists_false, false_or,
          not_false_eq_true, true_and, u, v]
        exact ⟨fun h => h.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inr h))
            (fun h => Or.inr (Or.inl h)),
          fun h => h.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inr h))
            (fun h => Or.inr (Or.inl h))⟩
      | cons c0 cs ih =>
        intro hle hclosed hsorted
        have hc0_le : c0 ≤ cmax := hle c0 List.mem_cons_self
        have hc0_lt : ∀ c ∈ cs, c0 < c := (List.pairwise_cons.mp hsorted).1
        have hcs_s : cs.Pairwise (· < ·) := (List.pairwise_cons.mp hsorted).2
        have hcs_le : ∀ c ∈ cs, c ≤ cmax := fun c hc => hle c (List.mem_cons_of_mem c0 hc)
        have hcs_cl : ∀ c ∈ cs, ∀ i : Fin k, c < u i → u i ≤ cmax → u i ∈ cs := by
          intro c hc i hci himax
          have hmem := hclosed c (List.mem_cons_of_mem c0 hc) i hci himax
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exfalso; linarith [hc0_lt c hc]
          · exact hmem'
        obtain ⟨Wp, hWp, hWp_ord⟩ := ih hcs_le hcs_cl hcs_s
        obtain ⟨W, hW, hW_ord⟩ := hclean_step a b c0 hU hWp
        refine ⟨W, hW, fun i j => ?_⟩
        rw [hW_ord]
        change StepOrder T1c T3c c0 (u i) (Wp ![a i, b i]) (u j) (Wp ![a j, b j]) ↔
          CascOrd (c0 :: cs) (u i) (v i) (u j) (v j)
        by_cases hi0 : u i ≤ c0 <;> by_cases hj0 : u j ≤ c0
        · -- Both `≤ c0 ≤ cmax`: neither exceeds any `c ∈ cs`, so `Wp` has `T1c.Le`!
          have him : u i ≤ cmax := hi0.trans hc0_le
          have hjm : u j ≤ cmax := hj0.trans hc0_le
          have hno_cs : ∀ p q : Fin k, u p ≤ c0 → u q ≤ c0 → ¬∃ c ∈ cs, u p ≤ c ∧ c < u q := by
            intro p q _ hq ⟨c, hc, _, hcu⟩; linarith [hc0_lt c hc]
          have hWp_le : Wp ![a i, b i] ≤ Wp ![a j, b j] ↔ T1c.Le (u i) (v i) (u j) (v j) := by
            rw [hWp_ord]
            simp only [CascOrd, him, hjm, not_lt.mpr him, not_lt.mpr hjm, false_and, and_false,
              false_or, true_and, hno_cs i j hi0 hj0, hno_cs j i hj0 hi0, not_false_eq_true]
          have hWp_ge : Wp ![a j, b j] ≤ Wp ![a i, b i] ↔ T1c.Le (u j) (v j) (u i) (v i) := by
            rw [hWp_ord]
            simp only [CascOrd, him, hjm, not_lt.mpr him, not_lt.mpr hjm, false_and, and_false,
              false_or, true_and, hno_cs j i hj0 hi0, hno_cs i j hi0 hj0, not_false_eq_true]
          have hno_c0 : ∀ p q : Fin k, u p ≤ c0 → u q ≤ c0 →
              ¬∃ c ∈ c0 :: cs, u p ≤ c ∧ c < u q := by
            intro p q _ hq ⟨c, hc, _, hcu⟩
            rcases List.mem_cons.mp hc with rfl | hc'
            · linarith
            · linarith [hc0_lt c hc']
          simp only [StepOrder, CascOrd, hi0, hj0, him, hjm, not_lt.mpr hi0, not_lt.mpr hj0,
            not_lt.mpr him, not_lt.mpr hjm, false_and, and_false, false_or, or_false, true_and,
            hno_c0 i j hi0 hj0, hno_c0 j i hj0 hi0, not_false_eq_true]
          -- Idempotence of clean `T1c` in its 2nd argument!
          rcases hT1c_clean with h | h | h | h <;> rw [h] at hWp_le hWp_ge ⊢
          · exact Iff.rfl
          · simp only [GridType.le_lex12] at hWp_le ⊢
            rw [hWp_le]
            rcases lt_trichotomy (u i) (u j) with hlt | heq | hgt
            · simp [hlt, hlt.ne]
            · simp [heq]
            · simp [hgt.not_gt, hgt.ne']
          · simp only [GridType.le_pi2] at hWp_le ⊢; exact hWp_le
          · simp only [GridType.le_lex21] at hWp_le hWp_ge ⊢
            rw [lt_iff_le_not_ge, le_antisymm_iff, hWp_le, hWp_ge]
            exact lex21_idem_iff
        · -- `u i ≤ c0 < u j`: LHS true, RHS true (either `cmax < u j`, or `u j ≤ cmax` via `c0`)!
          rw [not_le] at hj0
          have him : u i ≤ cmax := hi0.trans hc0_le
          have hL : StepOrder T1c T3c c0 (u i) (Wp ![a i, b i]) (u j) (Wp ![a j, b j]) :=
            Or.inl ⟨hi0, hj0⟩
          have hR : CascOrd (c0 :: cs) (u i) (v i) (u j) (v j) := by
            by_cases hjm : u j ≤ cmax
            · exact Or.inr (Or.inr ⟨him, hjm, Or.inl ⟨c0, List.mem_cons_self, hi0, hj0⟩⟩)
            · exact Or.inl ⟨him, not_le.mp hjm⟩
          exact iff_of_true hL hR
        · -- `u j ≤ c0 < u i`: LHS false, RHS false!
          rw [not_le] at hi0
          have hjm : u j ≤ cmax := hj0.trans hc0_le
          have hL : ¬StepOrder T1c T3c c0 (u i) (Wp ![a i, b i]) (u j) (Wp ![a j, b j]) := by
            simp [StepOrder, hi0.not_ge, hj0.not_gt]
          have hR : ¬CascOrd (c0 :: cs) (u i) (v i) (u j) (v j) := by
            rintro (⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, _, h1 | ⟨h2, _⟩⟩)
            · linarith
            · linarith
            · rcases h1 with ⟨c, hc, hic, hcj⟩
              rcases List.mem_cons.mp hc with rfl | hc'
              · linarith
              · linarith [hc0_lt c hc']
            · exact h2 ⟨c0, List.mem_cons_self, hj0, hi0⟩
          exact iff_of_false hL hR
        · -- Both `c0 < u i, u j`! `StepOrder` uses `T3c.Le (u i) (Wp i) (u j) (Wp j)`.
          rw [not_le] at hi0 hj0
          simp only [StepOrder, hi0, hj0, hi0.not_ge, hj0.not_ge, false_and, and_false, false_or,
            true_and]
          have hcons_eq : ∀ p q : Fin k, c0 < u p → c0 < u q →
              ((∃ c ∈ c0 :: cs, u p ≤ c ∧ c < u q) ↔ (∃ c ∈ cs, u p ≤ c ∧ c < u q)) := by
            intro p q hp _
            constructor
            · rintro ⟨c, hc, h1, h2⟩
              rcases List.mem_cons.mp hc with rfl | hc'
              · linarith
              · exact ⟨c, hc', h1, h2⟩
            · rintro ⟨c, hc, h1, h2⟩; exact ⟨c, List.mem_cons_of_mem c0 hc, h1, h2⟩
          have hR_eq : CascOrd (c0 :: cs) (u i) (v i) (u j) (v j) ↔
              CascOrd cs (u i) (v i) (u j) (v j) := by
            simp only [CascOrd, hcons_eq i j hi0 hj0, hcons_eq j i hj0 hi0]
          rw [hR_eq]
          rcases hT3c_clean with h3 | h3
          · rw [h3]; simp only [GridType.le_pi2]; exact hWp_ord i j
          · rw [h3]; simp only [GridType.le_lex21]
            rw [lt_iff_le_not_ge, le_antisymm_iff, hWp_ord i j, hWp_ord j i]
            -- Prove: if `Wp i = Wp j`, then `u i ≤ u j` is ALREADY consistent with `CascOrd cs`!
            by_cases him : u i ≤ cmax <;> by_cases hjm : u j ≤ cmax
            · -- Both `≤ cmax` and `> c0`, so BOTH `u i, u j ∈ cs`!
              have hui_cs : u i ∈ cs := by
                have hm := hclosed c0 List.mem_cons_self i hi0 him
                rcases List.mem_cons.mp hm with heq | hm'
                · linarith
                · exact hm'
              have huj_cs : u j ∈ cs := by
                have hm := hclosed c0 List.mem_cons_self j hj0 hjm
                rcases List.mem_cons.mp hm with heq | hm'
                · linarith
                · exact hm'
              rcases lt_trichotomy (u i) (u j) with hlt | heq | hgt
              · have hc1 : CascOrd cs (u i) (v i) (u j) (v j) :=
                  Or.inr (Or.inr ⟨him, hjm, Or.inl ⟨u i, hui_cs, le_rfl, hlt⟩⟩)
                have hc2 : ¬CascOrd cs (u j) (v j) (u i) (v i) := by
                  rintro (⟨_, h⟩ | ⟨h, _, _⟩ | ⟨_, _, ⟨c, _, h1, h2⟩ | ⟨h2, _⟩⟩)
                  · linarith
                  · linarith
                  · linarith
                  · exact h2 ⟨u i, hui_cs, le_rfl, hlt⟩
                simp [hc1, hc2]
              · rw [heq]; simp only [le_refl, and_true]
                by_cases hq : CascOrd cs (u j) (v j) (u j) (v i) <;> simp [hq]
              · have hc1 : ¬CascOrd cs (u i) (v i) (u j) (v j) := by
                  rintro (⟨_, h⟩ | ⟨h, _, _⟩ | ⟨_, _, ⟨c, _, h1, h2⟩ | ⟨h2, _⟩⟩)
                  · linarith
                  · linarith
                  · linarith
                  · exact h2 ⟨u j, huj_cs, le_rfl, hgt⟩
                have hc2 : CascOrd cs (u j) (v j) (u i) (v i) :=
                  Or.inr (Or.inr ⟨hjm, him, Or.inl ⟨u j, huj_cs, le_rfl, hgt⟩⟩)
                simp [hc1, hc2]
            · rw [not_le] at hjm
              have hc1 : CascOrd cs (u i) (v i) (u j) (v j) := Or.inl ⟨him, hjm⟩
              have hc2 : ¬CascOrd cs (u j) (v j) (u i) (v i) := by
                rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩) <;> linarith
              simp [hc1, hc2]
            · rw [not_le] at him
              have hc1 : ¬CascOrd cs (u i) (v i) (u j) (v j) := by
                rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩) <;> linarith
              have hc2 : CascOrd cs (u j) (v j) (u i) (v i) := Or.inl ⟨hjm, him⟩
              simp [hc1, hc2]
            · rw [not_le] at him hjm
              simp only [CascOrd, him, hjm, him.not_ge, hjm.not_ge, false_and, and_false, false_or,
                or_false, true_and, h3, GridType.le_lex21]
              exact lex21_idem_iff
    -- Apply `hstep_casc` to `cs := ((Finset.univ.image u).filter (· ≤ cmax)).sort (· ≤ ·)`.
    let S : Finset ℚ := (Finset.univ.image u).filter (· ≤ cmax)
    let cs : List ℚ := S.sort (· ≤ ·)
    have hcs_mem : ∀ q : ℚ, q ∈ cs ↔ q ∈ S := fun q => Finset.mem_sort (· ≤ ·)
    have hcs_le : ∀ c ∈ cs, c ≤ cmax := fun c hc => (Finset.mem_filter.mp ((hcs_mem c).mp hc)).2
    have hcs_cl : ∀ c ∈ cs, ∀ i : Fin k, c < u i → u i ≤ cmax → u i ∈ cs := fun _ _ i _ him =>
      (hcs_mem (u i)).mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ i), him⟩)
    have hcs_sorted : cs.Pairwise (· < ·) := by
      have hle_pw : cs.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
      have hnd : cs.Nodup := S.sort_nodup (· ≤ ·)
      exact (hle_pw.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
    obtain ⟨W, hW, hW_ord⟩ := hstep_casc cs hcs_le hcs_cl hcs_sorted
    refine ⟨W, hW, fun i j => (hW_ord i j).trans ?_⟩
    change CascOrd cs (u i) (v i) (u j) (v j) ↔
      StepOrder (if T1c = .pi1 then .pi1 else .lex12) T3c cmax (u i) (v i) (u j) (v j)
    simp only [CascOrd, StepOrder]
    by_cases him : u i ≤ cmax <;> by_cases hjm : u j ≤ cmax
    · have hui : u i ∈ cs :=
        (hcs_mem (u i)).mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ i), him⟩)
      have huj : u j ∈ cs :=
        (hcs_mem (u j)).mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ j), hjm⟩)
      simp only [him, hjm, not_lt.mpr him, not_lt.mpr hjm, false_and, and_false, false_or, or_false,
        true_and]
      rcases lt_trichotomy (u i) (u j) with hlt | heq | hgt
      · have h1 : ∃ c ∈ cs, u i ≤ c ∧ c < u j := ⟨u i, hui, le_rfl, hlt⟩
        split_ifs <;> simp [h1, GridType.le_lex12, hlt, hlt.le]
      · have hno : ¬∃ c ∈ cs, u j ≤ c ∧ c < u j := fun ⟨c, _, h1, h2⟩ => by linarith
        rw [heq]
        simp only [hno, false_or, not_false_eq_true, true_and]
        rcases hT1c_clean with h | h | h | h <;>
          simp [h, GridType.le_lex12, GridType.le_lex21, le_iff_lt_or_eq]
      · have hno : ¬∃ c ∈ cs, u i ≤ c ∧ c < u j := fun ⟨c, _, h1, h2⟩ => by linarith
        have h2 : ∃ c ∈ cs, u j ≤ c ∧ c < u i := ⟨u j, huj, le_rfl, hgt⟩
        split_ifs <;> simp [hno, h2, GridType.le_lex12, hgt.not_ge, hgt.not_gt, hgt.ne']
    · rw [not_le] at hjm; simp [him, hjm, hjm.not_ge, not_lt.mpr him]
    · rw [not_le] at him; simp [him, hjm, him.not_ge, not_lt.mpr hjm]
    · rw [not_le] at him hjm; simp [him, hjm, him.not_ge, hjm.not_ge]
  -- Now dispatch the 3 global cases on `(T1c, T3c)` to prove `opPp` or `opLl`!
  have hproj0 : IsStructurePolymorphism L (fun p : Fin 2 → ℚ => p 0) :=
    (isLocallyClosed_structurePolymorphisms L ℚ).1.proj_mem 0
  have hproj1 : IsStructurePolymorphism L (fun p : Fin 2 → ℚ => p 1) :=
    (isLocallyClosed_structurePolymorphisms L ℚ).1.proj_mem 1
  by_cases hpp_case : T1c = .pi1 ∧ T3c = .pi2
  · left
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r rows hrows
    let a : Fin k → ℚ := rows 0; let b : Fin k → ℚ := rows 1
    obtain ⟨W, hW, hW_ord⟩ := hcascade a b hproj0 hproj1 0
    have hW_mem := (isStructurePolymorphism_iff_forall_rel.mp hW) r rows hrows
    have hinv := (isTemporalRelation_iff_orderInvariant {x : Fin k → ℚ | Structure.RelMap r x}).mp
      (htemp.definable_rel r)
    refine hinv (fun i j => ?_) hW_mem
    have hWi : W (fun t => rows t i) = W ![a i, b i] := congrArg W (fin2_fun_eq_vec _)
    have hWj : W (fun t => rows t j) = W ![a j, b j] := congrArg W (fin2_fun_eq_vec _)
    have hPi : opPp (fun t => rows t i) = opPp ![a i, b i] := congrArg opPp (fin2_fun_eq_vec _)
    have hPj : opPp (fun t => rows t j) = opPp ![a j, b j] := congrArg opPp (fin2_fun_eq_vec _)
    rw [hWi, hWj, hPi, hPj, hW_ord i j, opPp_le_iff]
    simp only [StepOrder, ppPreorder_iff, hpp_case.1, hpp_case.2, ↓reduceIte,
      GridType.le_pi1, GridType.le_pi2, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hi : a i ≤ 0 <;> by_cases hj : a j ≤ 0
    · simp [hi, hj, not_lt.mpr hi, not_lt.mpr hj]
    · rw [not_le] at hj
      simp [hi, hj, hj.not_ge, not_lt.mpr hi, (lt_of_le_of_lt hi hj).le]
    · rw [not_le] at hi
      simp [hi, hj, hi.not_ge, not_lt.mpr hj]
    · rw [not_le] at hi hj
      simp [hi, hj, hi.not_ge, hj.not_ge]
  · right
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r rows hrows
    let a : Fin k → ℚ := rows 0; let b : Fin k → ℚ := rows 1
    have hinv := (isTemporalRelation_iff_orderInvariant {x : Fin k → ℚ | Structure.RelMap r x}).mp
      (htemp.definable_rel r)
    -- Produce a binary polymorphism `W` matching `opLl` on `(a, b)`!
    suffices hW_ex : ∃ W : (Fin 2 → ℚ) → ℚ, IsStructurePolymorphism L W ∧
        ∀ i j : Fin k, W ![a i, b i] ≤ W ![a j, b j] ↔ opLl ![a i, b i] ≤ opLl ![a j, b j] by
      obtain ⟨W, hW, hW_ord⟩ := hW_ex
      have hW_mem := (isStructurePolymorphism_iff_forall_rel.mp hW) r rows hrows
      refine hinv (fun i j => ?_) hW_mem
      have hWi : W (fun t => rows t i) = W ![a i, b i] := congrArg W (fin2_fun_eq_vec _)
      have hWj : W (fun t => rows t j) = W ![a j, b j] := congrArg W (fin2_fun_eq_vec _)
      have hLi : opLl (fun t => rows t i) = opLl ![a i, b i] := congrArg opLl (fin2_fun_eq_vec _)
      have hLj : opLl (fun t => rows t j) = opLl ![a j, b j] := congrArg opLl (fin2_fun_eq_vec _)
      rw [hWi, hWj, hLi, hLj]
      exact hW_ord i j
    by_cases hT1_pi1 : T1c = .pi1
    · -- Subcase A: `T1c = .pi1` and `T3c = .lex21`; compute `lex(f, b)`.
      have hT3_lex : T3c = .lex21 := hT3c_clean.resolve_left fun h => hpp_case ⟨hT1_pi1, h⟩
      obtain ⟨F, hF, hF_ord⟩ := hcascade a b hproj0 hproj1 0
      let c_lo : ℚ :=
        if hk : 0 < k then
          (Finset.univ.image b).min' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩ |>.image _) - 1
        else 0
      obtain ⟨W, hW, hW_ord⟩ := hclean_step a b c_lo hproj1 hF
      refine ⟨W, hW, fun i j => ?_⟩
      have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hbi : c_lo < b i := by
        simp only [c_lo, hk, ↓reduceDIte]
        linarith [Finset.min'_le _ _ (Finset.mem_image_of_mem b (Finset.mem_univ i))]
      have hbj : c_lo < b j := by
        simp only [c_lo, hk, ↓reduceDIte]
        linarith [Finset.min'_le _ _ (Finset.mem_image_of_mem b (Finset.mem_univ j))]
      rw [hW_ord i j, opLl_le_iff]
      simp only [StepOrder, hbi, hbj, hbi.not_ge, hbj.not_ge, false_and, and_false, false_or,
        true_and, hT3_lex, GridType.le_lex21, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [lt_iff_le_not_ge (a := F ![a i, b i]), le_antisymm_iff (a := F ![a i, b i]),
        hF_ord i j, hF_ord j i]
      simp only [StepOrder, hT1_pi1, hT3_lex, ↓reduceIte, GridType.le_pi1, GridType.le_lex21,
        llPreorder_iff,
        llStrictOrder_iff, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      by_cases hi : a i ≤ 0 <;> by_cases hj : a j ≤ 0
      · simp only [hi, hj, not_lt.mpr hi, not_lt.mpr hj, false_and, and_false, false_or, or_false,
          true_and]
        exact ll_subcaseA_le0
      · rw [not_le] at hj
        have hlt : a i < a j := lt_of_le_of_lt hi hj
        simp [hi, hj, not_lt.mpr hi, hj.not_ge, hlt, hlt.not_ge, hlt.ne]
      · rw [not_le] at hi
        have hlt : a j < a i := lt_of_le_of_lt hj hi
        simp [hi, hj, hi.not_ge, not_lt.mpr hj, hlt.not_gt, hlt.not_ge, hlt.ne']
      · rw [not_le] at hi hj
        simp only [hi, hj, hi.not_ge, hj.not_ge, false_and, and_false, false_or, true_and]
        exact ll_subcaseA_gt0
    · -- Subcase B: `T1c ≠ .pi1` (all 15 remaining cases)!
      -- First cascade on ALL of `b` (`c_hi := max b`) to get `F_yx` with `lex(b, a)` everywhere!
      let c_hi : ℚ :=
        if hk : 0 < k then
          (Finset.univ.image b).max' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩ |>.image _)
        else 0
      obtain ⟨Fyx, hFyx, hFyx_ord⟩ := hcascade a b hproj1 hproj0 c_hi
      obtain ⟨W, hW, hW_ord⟩ := hcascade a b hproj0 hFyx 0
      refine ⟨W, hW, fun i j => ?_⟩
      have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hbi : b i ≤ c_hi := by
        simp only [c_hi, hk, ↓reduceDIte]
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
      have hbj : b j ≤ c_hi := by
        simp only [c_hi, hk, ↓reduceDIte]
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem b (Finset.mem_univ j))
      have hFyx_le : Fyx ![a i, b i] ≤ Fyx ![a j, b j] ↔
          b i < b j ∨ (b i = b j ∧ a i ≤ a j) := by
        rw [hFyx_ord i j]
        simp only [StepOrder, hbi, hbj, not_lt.mpr hbi, not_lt.mpr hbj, false_and, and_false,
          false_or, or_false, true_and, hT1_pi1, ↓reduceIte, GridType.le_lex12,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      have hFyx_ge : Fyx ![a j, b j] ≤ Fyx ![a i, b i] ↔
          b j < b i ∨ (b j = b i ∧ a j ≤ a i) := by
        rw [hFyx_ord j i]
        simp only [StepOrder, hbi, hbj, not_lt.mpr hbi, not_lt.mpr hbj, false_and, and_false,
          false_or, or_false, true_and, hT1_pi1, ↓reduceIte, GridType.le_lex12,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hW_ord i j, opLl_le_iff]
      simp only [StepOrder, hT1_pi1, ↓reduceIte, GridType.le_lex12, llPreorder_iff,
        llStrictOrder_iff, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      by_cases hi : a i ≤ 0 <;> by_cases hj : a j ≤ 0
      · simp only [hi, hj, not_lt.mpr hi, not_lt.mpr hj, false_and, and_false, false_or, or_false,
          true_and, hFyx_le]
        exact ll_subcaseB_le0
      · rw [not_le] at hj
        have hlt : a i < a j := lt_of_le_of_lt hi hj
        simp [hi, hj, not_lt.mpr hi, hj.not_ge, hlt, hlt.ne]
      · rw [not_le] at hi
        have hlt : a j < a i := lt_of_le_of_lt hj hi
        simp [hi, hj, hi.not_ge, not_lt.mpr hj, hlt.not_gt, hlt.ne']
      · rw [not_le] at hi hj
        simp only [hi, hj, hi.not_ge, hj.not_ge, false_and, and_false, false_or, true_and]
        rcases hT3c_clean with h3 | h3
        · rw [h3]; simp only [GridType.le_pi2, hFyx_le]
          exact ll_subcaseB_gt0_pi2
        · rw [h3, GridType.le_lex21]
          rw [lt_iff_le_not_ge (a := Fyx ![a i, b i]), le_antisymm_iff (a := Fyx ![a i, b i]),
            hFyx_le, hFyx_ge]
          exact ll_subcaseB_gt0_lex21

/-- Duality helper: transporting a temporal structure `(L, ℚ)` to its order-reversal dual
`dualRatStructure L` negates every relation, flips `<` to `>` (which still pp-defines `<`), and
conjugates polymorphisms by `dualOp`. -/
@[instance_reducible]
private def dualStruct (L : Language.{0, 0}) [L.Structure ℚ] : L.Structure ℚ where
  funMap fn xs := -Structure.funMap fn (fun i => -xs i)
  RelMap r xs := Structure.RelMap r (fun i => -xs i)

private theorem dualStruct_isTemporal (L : Language.{0, 0}) [L.IsRelational]
    [st : L.Structure ℚ] [htemp : IsTemporalStructure L] :
    @IsTemporalStructure L _ (dualStruct L) := by
  let _ : L.Structure ℚ := dualStruct L
  refine ⟨fun {k} r => ?_⟩
  have h1 := (isTemporalRelation_iff_orderInvariant
    {x : Fin k → ℚ | @Structure.RelMap L ℚ st k r x}).mp
    (htemp.definable_rel r)
  rw [isTemporalRelation_iff_orderInvariant]
  intro a b hab ha
  change @Structure.RelMap L ℚ st k r (fun i => -b i)
  refine h1 (fun i j => ?_) ha
  simp only [neg_le_neg_iff]
  exact hab j i

private theorem dualStruct_poly_iff {L : Language.{0, 0}} [L.IsRelational] [st : L.Structure ℚ]
    {m : ℕ} (f : (Fin m → ℚ) → ℚ) :
    @IsStructurePolymorphism L ℚ (dualStruct L) m f ↔
      @IsStructurePolymorphism L ℚ st m (dualOp f) := by
  rw [@isStructurePolymorphism_iff_forall_rel L _ ℚ (dualStruct L),
    @isStructurePolymorphism_iff_forall_rel L _ ℚ st]
  constructor <;> intro h k r
  · have h' := isPolymorphism_dualOp_dualRel_iff (dualOp f)
      {x : Fin k → ℚ | @Structure.RelMap L ℚ st k r x}
    rw [dualOp_dualOp] at h'
    exact h'.mp (h r)
  · have h' := isPolymorphism_dualOp_dualRel_iff (dualOp f)
      {x : Fin k → ℚ | @Structure.RelMap L ℚ st k r x}
    rw [dualOp_dualOp] at h'
    exact h'.mpr (h r)

private theorem dualStruct_ppDef_lt {L : Language.{0, 0}} [L.IsRelational] [st : L.Structure ℚ]
    [htemp : IsTemporalStructure L]
    (hlt_pp : @IsPPDefinable L ℚ st (Fin 2) relLt) :
    @IsPPDefinable L ℚ (dualStruct L) (Fin 2) relLt := by
  have htempD := dualStruct_isTemporal L
  rw [@isPPDefinable_iff_forall_polymorphism_of_temporal L _ (dualStruct L) htempD]
  intro m hm f hf
  have hdual : @IsStructurePolymorphism L ℚ st m (dualOp f) := (dualStruct_poly_iff f).mp hf
  have hlt := hlt_pp.isPolymorphism hm hdual
  intro rows hrows
  have hneg : ∀ j : Fin m, (fun i : Fin 2 => -rows j (1 - i)) ∈ relLt := fun j => by
    change -rows j (1 - 0) < -rows j (1 - 1)
    have hj : rows j 0 < rows j 1 := hrows j
    simpa [neg_lt_neg_iff] using hj
  have hres := hlt (fun j i => -rows j (1 - i)) hneg
  change dualOp f (fun j => -rows j (1 - 0)) < dualOp f (fun j => -rows j (1 - 1)) at hres
  simp only [dualOp_eq, neg_neg, neg_lt_neg_iff] at hres
  exact hres

/-- **Non-betweenness dichotomy (Bodirsky–Kára 2010).** If a temporal structure `(L, ℚ)` primitively
positively defines `<` and is preserved by none of `opPp`, `dualOp opPp`, `opLl`, `dualOp opLl`,
then `(L, ℚ)` primitively positively defines `relBetw`. -/
theorem lt_not_pp_not_ll_implies_ppDef_betw (L : Language.{0, 0}) [L.IsRelational]
    [st : L.Structure ℚ]
    [htemp : IsTemporalStructure L]
    (hlt_pp : IsPPDefinable L ℚ relLt)
    (hpp : ¬IsStructurePolymorphism L opPp)
    (hdpp : ¬IsStructurePolymorphism L (dualOp opPp))
    (hll : ¬IsStructurePolymorphism L opLl)
    (hdll : ¬IsStructurePolymorphism L (dualOp opLl)) :
    IsPPDefinable L ℚ relBetw := by
  classical
  rw [isPPDefinable_iff_forall_polymorphism_of_temporal]
  intro m hm f hf
  by_contra hnot_betw
  unfold IsPolymorphism at hnot_betw
  push Not at hnot_betw
  obtain ⟨rows, hrows, hres⟩ := hnot_betw
  -- Step 1: arity reduction `m → 2` preserving `(0, 1, 2)` and `(2, 1, 0)` rows!
  have hex_iso : ∀ j : Fin m,
      ∃ α : ℚ ≃o ℚ,
        (rows j 0 < rows j 1 ∧ rows j 1 < rows j 2 ∧
          α 0 = rows j 0 ∧ α 1 = rows j 1 ∧ α 2 = rows j 2) ∨
        (rows j 2 < rows j 1 ∧ rows j 1 < rows j 0 ∧
          α 2 = rows j 0 ∧ α 1 = rows j 1 ∧ α 0 = rows j 2) := by
    intro j
    rcases hrows j with ⟨h01, h12⟩ | ⟨h21, h10⟩
    · obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating ![0, 1, 2] (rows j)
        (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢)
        (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> linarith)
      exact ⟨α, Or.inl ⟨h01, h12, hα 0, hα 1, hα 2⟩⟩
    · obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating ![0, 1, 2] ![rows j 2, rows j 1, rows j 0]
        (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢)
        (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> linarith)
      exact ⟨α, Or.inr ⟨h21, h10, hα 2, hα 1, hα 0⟩⟩
  choose α hα using hex_iso
  let isInc (j : Fin m) : Bool := decide (rows j 0 < rows j 1 ∧ rows j 1 < rows j 2)
  let g : (Fin 2 → ℚ) → ℚ := fun p =>
    f fun j => if isInc j then α j (p 0) else α j (p 1)
  have hg_pol : IsStructurePolymorphism L g := by
    have hcl := (isLocallyClosed_structurePolymorphisms L ℚ).1
    have hcomp := hcl.comp_mem hf
      (g := fun j (p : Fin 2 → ℚ) => if isInc j then α j (p 0) else α j (p 1))
      (fun j => by
        by_cases hj : isInc j = true
        · simp only [hj, ↓reduceIte]
          change IsStructurePolymorphism L (fun p : Fin 2 → ℚ => α j (p 0))
          rw [isStructurePolymorphism_iff_forall_rel]
          intro k r rs hrs
          exact (isStructurePolymorphism_iff_forall_rel.mp (orderIso_mem_pol (α j))) r
            (fun _ => rs 0) (fun _ => hrs 0)
        · have hjf : isInc j = false := Bool.eq_false_iff.mpr hj
          simp only [hjf, Bool.false_eq_true, ↓reduceIte]
          change IsStructurePolymorphism L (fun p : Fin 2 → ℚ => α j (p 1))
          rw [isStructurePolymorphism_iff_forall_rel]
          intro k r rs hrs
          exact (isStructurePolymorphism_iff_forall_rel.mp (orderIso_mem_pol (α j))) r
            (fun _ => rs 1) (fun _ => hrs 1))
    exact hcomp
  have hg_vals : g ![0, 2] = f (fun j => rows j 0) ∧
      g ![1, 1] = f (fun j => rows j 1) ∧ g ![2, 0] = f (fun j => rows j 2) := by
    refine ⟨congrArg f (funext fun j => ?_), congrArg f (funext fun j => ?_),
      congrArg f (funext fun j => ?_)⟩
    · rcases hα j with ⟨h1, h2, e0, _, _⟩ | ⟨h1, h2, e2, _, _⟩
      · simp [isInc, h1, h2, e0]
      · have hnot : ¬(rows j 0 < rows j 1 ∧ rows j 1 < rows j 2) := by rintro ⟨a, _⟩; linarith
        simp [isInc, hnot, e2]
    · rcases hα j with ⟨h1, h2, _, e1, _⟩ | ⟨h1, h2, _, e1, _⟩
      · simp [isInc, h1, h2, e1]
      · have hnot : ¬(rows j 0 < rows j 1 ∧ rows j 1 < rows j 2) := by rintro ⟨a, _⟩; linarith
        simp [isInc, hnot, e1]
    · rcases hα j with ⟨h1, h2, _, _, e2⟩ | ⟨h1, h2, _, _, e0⟩
      · simp [isInc, h1, h2, e2]
      · have hnot : ¬(rows j 0 < rows j 1 ∧ rows j 1 < rows j 2) := by rintro ⟨a, _⟩; linarith
        simp [isInc, hnot, e0]
  have hg_not_betw : ¬((g ![0, 2] < g ![1, 1] ∧ g ![1, 1] < g ![2, 0]) ∨
      (g ![2, 0] < g ![1, 1] ∧ g ![1, 1] < g ![0, 2])) := by
    rw [hg_vals.1, hg_vals.2.1, hg_vals.2.2]; exact hres
  -- Either `g ![0, 2] ≤ g ![1, 1] ∧ g ![2, 0] ≤ g ![1, 1]` (direct), or
  -- `g ![1, 1] ≤ g ![0, 2] ∧ g ![1, 1] ≤ g ![2, 0]` (dual!).
  have hdip : (g ![0, 2] ≤ g ![1, 1] ∧ g ![2, 0] ≤ g ![1, 1]) ∨
      (g ![1, 1] ≤ g ![0, 2] ∧ g ![1, 1] ≤ g ![2, 0]) := by
    by_contra h
    push Not at h
    rcases le_total (g ![0, 2]) (g ![1, 1]) with h1 | h1
    · have h2 : g ![1, 1] < g ![2, 0] := h.1 h1
      by_cases heq : g ![0, 2] = g ![1, 1]
      · exact (h.2 heq.ge).not_ge h2.le
      · exact hg_not_betw (Or.inl ⟨lt_of_le_of_ne h1 heq, h2⟩)
    · have h2 : g ![2, 0] < g ![1, 1] := h.2 h1
      by_cases heq : g ![1, 1] = g ![0, 2]
      · exact (h.1 heq.ge).not_ge h2.le
      · exact hg_not_betw (Or.inr ⟨h2, lt_of_le_of_ne h1 heq⟩)
  rcases hdip with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · rcases binary_dip_implies_opPp_or_opLl hlt_pp hg_pol hd1 hd2 with h1 | h2
    · exact hpp h1
    · exact hll h2
  · -- Apply the positive-dip lemma to `dualOp g` (shifted by `-2`) in `dualStruct L`!
    have htempD := @dualStruct_isTemporal L _ st htemp
    have hltD := @dualStruct_ppDef_lt L _ st htemp hlt_pp
    let shift : ℚ ≃o ℚ := OrderIso.addRight (-2 : ℚ)
    let gd : (Fin 2 → ℚ) → ℚ := fun p => dualOp g ![shift (p 0), shift (p 1)]
    have hgd_pol : @IsStructurePolymorphism L ℚ (@dualStruct L st) 2 gd := by
      have hgD : @IsStructurePolymorphism L ℚ (@dualStruct L st) 2 (dualOp g) := by
        rw [@dualStruct_poly_iff L _ st, dualOp_dualOp]; exact hg_pol
      exact @binary_precomp_iso_mem_pol L _ (@dualStruct L st) htempD (dualOp g) hgD shift shift
    have hgd1 : gd ![0, 2] ≤ gd ![1, 1] := by
      change -g ![-((0 : ℚ) + -2), -((2 : ℚ) + -2)] ≤ -g ![-((1 : ℚ) + -2), -((1 : ℚ) + -2)]
      have h0 : ![-((0 : ℚ) + -2), -((2 : ℚ) + -2)] = ![(2 : ℚ), 0] := by
        ext i; fin_cases i <;> norm_num
      have h1 : ![-((1 : ℚ) + -2), -((1 : ℚ) + -2)] = ![(1 : ℚ), 1] := by
        ext i; fin_cases i <;> norm_num
      rw [h0, h1, neg_le_neg_iff]; exact hd2
    have hgd2 : gd ![2, 0] ≤ gd ![1, 1] := by
      change -g ![-((2 : ℚ) + -2), -((0 : ℚ) + -2)] ≤ -g ![-((1 : ℚ) + -2), -((1 : ℚ) + -2)]
      have h0 : ![-((2 : ℚ) + -2), -((0 : ℚ) + -2)] = ![(0 : ℚ), 2] := by
        ext i; fin_cases i <;> norm_num
      have h1 : ![-((1 : ℚ) + -2), -((1 : ℚ) + -2)] = ![(1 : ℚ), 1] := by
        ext i; fin_cases i <;> norm_num
      rw [h0, h1, neg_le_neg_iff]; exact hd1
    rcases @binary_dip_implies_opPp_or_opLl L _ (@dualStruct L st) htempD hltD gd hgd_pol hgd1 hgd2
      with h1 | h2
    · exact hdpp ((@dualStruct_poly_iff L _ st 2 opPp).mp h1)
    · exact hdll ((@dualStruct_poly_iff L _ st 2 opLl).mp h2)

end NonBetwDichotomy

end PaperLib.Temporal
