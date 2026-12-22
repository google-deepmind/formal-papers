module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.OrdPairing
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import PaperLib.Probability.Combinatorics.ConfigurationModel.OrdSurvival
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Exploration Martingale, Remaining-Stub Concentration, and Uniform Active-Stub Bounds

Martingale concentration for the order-driven configuration model exploration on `StubOrder d m`:
prefix-fiber conditional expectation (`ordMean_prefix_indicator`), the stopped living-stub
martingale (`stopLiving`, `livingMartingale`), Chebyshev concentration for `nRem`
(`ordProb_nRem_chebyshev`, `ordProb_nRem_div_card_le`), and uniform-in-rank grid concentration
for `unpertActive` (`ordProb_uniform_unpertActive`).

## Main definitions

- `stopLiving`, `livingMartingale`.

## Main results

- `ordMean_prefix_indicator`, `ordMean_livingMartingale_step`, `ordMean_livingMartingale`,
  `ordVar_livingMartingale_le`, `nRem_sub_scaled_martingale_abs_le`, `ordProb_nRem_chebyshev`,
  `ordProb_nRem_div_card_le`, `ordProb_uniform_unpertActive`.

## References

- S. Janson and M. J. Łuczak (2009), *A new approach to the giant component problem*,
  Random Structures & Algorithms **34**(2), 197–216, doi:10.1002/rsa.20231.
-/

public section

open Finset
open ProbabilityTheory.ConfigurationModel

namespace PaperLib.ProbabilityTheory.ConfigurationModel

/-! ### 1. Prefix-Fiber Conditional Expectation on `StubOrder d m` -/

section PrefixFiber

private theorem card_equiv_at {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {k : ℕ} (hα : Fintype.card α = k) (hβ : Fintype.card β = k)
    (a₀ : α) (b₀ : β) : Fintype.card {g : α ≃ β // g a₀ = b₀} = (k - 1).factorial := by
  let A' := {a : α // a ≠ a₀}; let B' := {b : β // b ≠ b₀}
  have hA' : Fintype.card A' = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hα]
  have hB' : Fintype.card B' = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hβ]
  let toRest : {g : α ≃ β // g a₀ = b₀} → (A' ≃ B') := fun ⟨g, hg⟩ ↦
    ⟨fun a ↦ ⟨g a.val, fun h ↦ a.property (g.injective (h.trans hg.symm))⟩,
      fun b ↦ ⟨g.symm b.val, fun h ↦ b.property ((g.apply_symm_apply b.val).symm.trans (h ▸ hg))⟩,
      fun a ↦ Subtype.ext (g.symm_apply_apply a.val),
      fun b ↦ Subtype.ext (g.apply_symm_apply b.val)⟩
  let ofRest : (A' ≃ B') → {g : α ≃ β // g a₀ = b₀} := fun h ↦
    let f : α → β := fun a ↦ if ha : a = a₀ then b₀ else (h ⟨a, ha⟩).val
    have hinj : Function.Injective f := fun x y hxy ↦ by
      dsimp only [f] at hxy
      by_cases hx : x = a₀ <;> by_cases hy : y = a₀ <;> simp only [hx, hy, ↓reduceDIte] at hxy
      · exact hx.trans hy.symm
      · exact ((h ⟨y, hy⟩).property hxy.symm).elim
      · exact ((h ⟨x, hx⟩).property hxy).elim
      · exact congrArg Subtype.val (h.injective (Subtype.ext hxy))
    ⟨Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hα.trans hβ.symm⟩),
      by change (if ha : a₀ = a₀ then b₀ else _) = b₀; simp⟩
  let heq : {g : α ≃ β // g a₀ = b₀} ≃ (A' ≃ B') := ⟨toRest, ofRest,
    fun ⟨g, hg⟩ ↦ Subtype.ext (Equiv.ext fun a ↦ by
      change (if ha : a = a₀ then b₀ else g a) = g a
      split_ifs with ha <;> [exact ha ▸ hg.symm; rfl]),
    fun h ↦ Equiv.ext fun a ↦ Subtype.ext (by
      change (if ha : a.val = a₀ then b₀ else (h ⟨a.val, ha⟩).val) = (h a).val
      simp only [a.property, ↓reduceDIte, Subtype.coe_eta])⟩
  rw [Fintype.card_congr heq, Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hA')
    (Fintype.equivFinOfCardEq hB')), Fintype.card_perm, Fintype.card_fin]

private theorem sum_equiv_indicator {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {k : ℕ} (hk : 0 < k)
    (hα : Fintype.card α = k) (hβ : Fintype.card β = k) (a₀ : α) (T : Finset β) :
    (∑ g : α ≃ β, if g a₀ ∈ T then (1 : ℝ) else 0) = ∑ _g : α ≃ β, (#T : ℝ) / (k : ℝ) := by
  have hcardE : Fintype.card (α ≃ β) = k.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hα)
      (Fintype.equivFinOfCardEq hβ)), Fintype.card_perm, Fintype.card_fin]
  have hlhs : (∑ g : α ≃ β, if g a₀ ∈ T then (1 : ℝ) else 0) =
      (#T : ℝ) * ((k - 1).factorial : ℝ) := by
    simp_rw [show ∀ g : α ≃ β, (if g a₀ ∈ T then (1 : ℝ) else 0) =
      ∑ b ∈ T, if g a₀ = b then (1 : ℝ) else 0 from
      fun g ↦ (sum_ite_eq T (g a₀) (fun _ ↦ (1 : ℝ))).symm]
    rw [sum_comm, sum_congr rfl fun b _ ↦ by
      rw [sum_boole, ← Fintype.card_subtype, card_equiv_at hα hβ a₀ b], sum_const, nsmul_eq_mul]
  have hrhs : (∑ _g : α ≃ β, (#T : ℝ) / (k : ℝ)) = (#T : ℝ) * ((k - 1).factorial : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, hcardE]
    have hfac : k.factorial = k * (k - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hk]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [hfac, Nat.cast_mul]; field_simp
  exact hlhs.trans hrhs.symm

private theorem card_fin_ge' (N r : ℕ) : Fintype.card {x : Fin N // r ≤ x.val} = N - r := by
  rw [Fintype.card_subtype, Finset.card_bij (t := Ico r N) (fun x _ ↦ x.val)
    (fun x hx ↦ mem_Ico.mpr ⟨(mem_filter.mp hx).2, x.isLt⟩) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun b hb ↦ ⟨⟨b, (mem_Ico.mp hb).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hb).1⟩, rfl⟩),
    Nat.card_Ico]

/-- Prefix-fiber conditional expectation on `StubOrder d m`: if `G` and `S` depend only on the
first `r` entries of `ord` and every stub in `S ord` has rank at least `r`, then the indicator of
`ord r ∈ S ord` may be replaced inside `ordMean` by `#(S ord) / (2 * m - r)`. -/
theorem ordMean_prefix_indicator {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {m : ℕ}
    (hm : degreeSequenceSum d = 2 * m) {r : ℕ} (hr : r < 2 * m)
    (G : StubOrder d m → ℝ) (S : StubOrder d m → Finset (Stub d))
    (hG : ∀ ord₁ ord₂, (∀ i : Fin (2 * m), i.val < r → ord₁ i = ord₂ i) → G ord₁ = G ord₂)
    (hS : ∀ ord₁ ord₂, (∀ i : Fin (2 * m), i.val < r → ord₁ i = ord₂ i) → S ord₁ = S ord₂)
    (hS_ge : ∀ ord, ∀ s ∈ S ord, r ≤ (ord.symm s).val) :
    ordMean (fun ord ↦ G ord * (if ord ⟨r, hr⟩ ∈ S ord then (1 : ℝ) else 0)) =
      ordMean (fun ord ↦ G ord * ((#(S ord) : ℝ) / ((2 * m - r : ℕ) : ℝ))) := by
  classical
  rw [ordMean_def, ordMean_def]; congr 1
  have hcardStub : Fintype.card (Stub d) = 2 * m := by rw [card_stub, hm]
  let Pref := Fin r ↪ Stub d; let Idx := {i : Fin (2 * m) // r ≤ i.val}
  let Rem (f : Pref) := {s : Stub d // ∀ j : Fin r, f j ≠ s}; let Tail (f : Pref) := Idx ≃ Rem f
  let toSigma : StubOrder d m → Σ f : Pref, Tail f := fun ord ↦
    ⟨⟨fun j ↦ ord ⟨j.val, j.isLt.trans hr⟩, fun _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val (ord.injective h); simpa using this)⟩,
      ⟨fun i ↦ ⟨ord i.val, fun j h ↦ by
          have := congrArg Fin.val (ord.injective h); dsimp at this; omega⟩,
        fun s ↦ ⟨ord.symm s.val, by
          by_contra hlt; push Not at hlt
          exact s.property ⟨(ord.symm s.val).val, hlt⟩
            (show ord ⟨(ord.symm s.val).val, _⟩ = s.val by
              rw [Fin.eta, ord.apply_symm_apply])⟩,
        fun i ↦ Subtype.ext (ord.symm_apply_apply i.val),
        fun s ↦ Subtype.ext (ord.apply_symm_apply s.val)⟩⟩
  let ofSigma : (Σ f : Pref, Tail f) → StubOrder d m := fun ⟨f, g⟩ ↦
    let toF : Fin (2 * m) → Stub d := fun i ↦
      if hi : i.val < r then f ⟨i.val, hi⟩ else (g ⟨i, Nat.not_lt.mp hi⟩).val
    have hinj : Function.Injective toF := fun i₁ i₂ h ↦ by
      dsimp only [toF] at h
      by_cases h1 : i₁.val < r <;> by_cases h2 : i₂.val < r <;>
        simp only [h1, h2, ↓reduceDIte] at h
      · exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) (f.injective h))
      · exact ((g ⟨i₂, Nat.not_lt.mp h2⟩).property ⟨i₁.val, h1⟩ h).elim
      · exact ((g ⟨i₁, Nat.not_lt.mp h1⟩).property ⟨i₂.val, h2⟩ h.symm).elim
      · exact congrArg Subtype.val (g.injective (Subtype.ext h))
    Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
      ⟨hinj, by rw [Fintype.card_fin, hcardStub]⟩)
  let hequiv : StubOrder d m ≃ Σ f : Pref, Tail f := ⟨toSigma, ofSigma,
    fun ord ↦ Equiv.ext fun i ↦ by
      change (if hi : i.val < r then ord ⟨i.val, hi.trans hr⟩ else ord i) = ord i
      split_ifs <;> rfl,
    fun ⟨f, g⟩ ↦ by
      have hfst : (toSigma (ofSigma ⟨f, g⟩)).1 = f := by
        apply Function.Embedding.ext; intro j
        change (if hi : j.val < r then f ⟨j.val, hi⟩ else _) = f j
        simp only [j.isLt, ↓reduceDIte, Fin.eta]
      have hsnd : ∀ (f₁ f₂ : Pref) (h : f₁ = f₂) (g₁ : Tail f₁) (g₂ : Tail f₂),
          (∀ i, (g₁ i).val = (g₂ i).val) → HEq g₁ g₂ := by
        rintro _ _ rfl _ _ h; exact heq_of_eq (Equiv.ext fun i ↦ Subtype.ext (h i))
      refine Sigma.ext hfst (hsnd _ _ hfst _ _ fun i ↦ ?_)
      change (if hi : i.val.val < r then f ⟨i.val.val, hi⟩
        else (g ⟨i.val, Nat.not_lt.mp hi⟩).val) = (g i).val
      simp only [Nat.not_lt.mpr i.property, ↓reduceDIte, Subtype.coe_eta]⟩
  have hof_lt : ∀ (f : Pref) (g : Tail f) (i : Fin (2 * m)) (hi : i.val < r),
      ofSigma ⟨f, g⟩ i = f ⟨i.val, hi⟩ := fun f g i hi ↦ by
    change (if h : i.val < r then f ⟨i.val, h⟩ else _) = f ⟨i.val, hi⟩
    simp only [hi, ↓reduceDIte]
  have hof_r : ∀ (f : Pref) (g : Tail f), ofSigma ⟨f, g⟩ ⟨r, hr⟩ = (g ⟨⟨r, hr⟩, le_rfl⟩).val :=
    fun f g ↦ by
      change (if h : r < r then f ⟨r, h⟩ else (g ⟨⟨r, hr⟩, Nat.not_lt.mp h⟩).val) = _
      simp only [lt_irrefl, ↓reduceDIte]
  rw [← Fintype.sum_equiv hequiv.symm
      (fun x ↦ G (ofSigma x) * (if ofSigma x ⟨r, hr⟩ ∈ S (ofSigma x) then (1 : ℝ) else 0)) _
      (fun _ ↦ rfl),
    ← Fintype.sum_equiv hequiv.symm
      (fun x ↦ G (ofSigma x) * ((#(S (ofSigma x)) : ℝ) / ((2 * m - r : ℕ) : ℝ))) _ (fun _ ↦ rfl),
    Fintype.sum_sigma, Fintype.sum_sigma]
  refine sum_congr rfl fun f _ ↦ ?_
  have hcIdx : Fintype.card Idx = 2 * m - r := card_fin_ge' (2 * m) r
  have hcRem : Fintype.card (Rem f) = 2 * m - r := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun s ↦ by
        simp only [mem_image, mem_univ, true_and, not_exists, ne_eq] :
        Rem f ≃ {s : Stub d // s ∉ univ.image f}),
      Fintype.card_subtype_compl, Fintype.card_coe, hcardStub,
      card_image_of_injective _ f.injective, card_univ, Fintype.card_fin]
  let g₀ : Tail f := Fintype.equivOfCardEq (hcIdx.trans hcRem.symm); let ord₀ := ofSigma ⟨f, g₀⟩
  have hagree : ∀ g : Tail f, ∀ i : Fin (2 * m), i.val < r → ofSigma ⟨f, g⟩ i = ord₀ i :=
    fun g i hi ↦ by rw [hof_lt f g i hi, hof_lt f g₀ i hi]
  let T : Finset (Rem f) := univ.filter fun s : Rem f ↦ s.val ∈ S ord₀
  have hTcard : #T = #(S ord₀) := Finset.card_bij (fun s _ ↦ s.val)
    (fun _ hs ↦ (mem_filter.mp hs).2) (fun _ _ _ _ h ↦ Subtype.ext h) fun s hs ↦
      ⟨⟨s, fun j hj ↦ by
        have hge := hS_ge ord₀ s hs
        rw [ord₀.injective (by
          rw [ord₀.apply_symm_apply, hof_lt f g₀ ⟨j.val, j.isLt.trans hr⟩ j.isLt, hj] :
          ord₀ (ord₀.symm s) = ord₀ ⟨j.val, j.isLt.trans hr⟩)] at hge
        exact absurd hge (Nat.not_le_of_lt j.isLt)⟩,
      mem_filter.mpr ⟨mem_univ _, hs⟩, rfl⟩
  simp_rw [fun g : Tail f ↦ hG _ _ (hagree g), fun g : Tail f ↦ hS _ _ (hagree g), hof_r,
    ← mul_sum]; congr 1
  simp_rw [show ∀ g : Tail f, (g ⟨⟨r, hr⟩, le_rfl⟩).val ∈ S ord₀ ↔ g ⟨⟨r, hr⟩, le_rfl⟩ ∈ T from
    fun g ↦ by simp only [T, mem_filter, mem_univ, true_and], ← hTcard]
  exact sum_equiv_indicator (by omega : 0 < 2 * m - r) hcIdx hcRem ⟨⟨r, hr⟩, le_rfl⟩ T

end PrefixFiber

/-! ### 2. Stopped Living-Stub Martingale and `nRem` Chebyshev Bound -/

section LivingMartingale

variable {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ} {m : ℕ}

omit [LinearOrder V] in
private theorem degreeSequenceSum_of_stubOrder (ord : StubOrder d m) :
    degreeSequenceSum d = 2 * m := by
  rw [← card_stub, ← Fintype.card_congr ord, Fintype.card_fin]

private theorem living_card_antitone (v₀ : V) (ord : StubOrder d m) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    #(runExplore d v₀ ord r₂).living ≤ #(runExplore d v₀ ord r₁).living := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    by_cases hk : k < 2 * m
    · rw [living_card_step v₀ ord hk]; split_ifs <;> omega
    · rw [runExplore_succ_of_le d v₀ ord (Nat.not_lt.mp hk)]; exact ih

private theorem stopLiving_set_nonempty (v₀ : V) (ord : StubOrder d m) :
    ((range (2 * m + 1)).filter fun r ↦ #(runExplore d v₀ ord r).living ≤ 1).Nonempty :=
  ⟨2 * m, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _), by
    rw [(runExplore_end (degreeSequenceSum_of_stubOrder ord) v₀ ord).1, card_empty]; omega⟩⟩

/-- Stopping rank: the smallest `r ≤ 2 * m` at which `#(runExplore d v₀ ord r).living ≤ 1`. -/
def stopLiving (v₀ : V) (ord : StubOrder d m) : ℕ :=
  ((range (2 * m + 1)).filter fun r ↦ #(runExplore d v₀ ord r).living ≤ 1).min'
    (stopLiving_set_nonempty v₀ ord)

private theorem stopLiving_mem (v₀ : V) (ord : StubOrder d m) :
    stopLiving v₀ ord ≤ 2 * m ∧ #(runExplore d v₀ ord (stopLiving v₀ ord)).living ≤ 1 := by
  have hm := mem_filter.mp (Finset.min'_mem _ (stopLiving_set_nonempty v₀ ord))
  exact ⟨Nat.lt_succ_iff.mp (mem_range.mp hm.1), hm.2⟩

/-- The stopping rank `stopLiving v₀ ord` is at most `2 * m`. -/
theorem stopLiving_le_two_mul (v₀ : V) (ord : StubOrder d m) : stopLiving v₀ ord ≤ 2 * m :=
  (stopLiving_mem v₀ ord).1

/-- Characterization of `stopLiving v₀ ord ≤ r` for `r ≤ 2 * m`. -/
theorem stopLiving_le_iff (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r ≤ 2 * m) :
    stopLiving v₀ ord ≤ r ↔ #(runExplore d v₀ ord r).living ≤ 1 :=
  ⟨fun h ↦ (living_card_antitone v₀ ord h).trans (stopLiving_mem v₀ ord).2,
    fun h ↦ Finset.min'_le _ r (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr), h⟩)⟩

/-- Characterization of `r < stopLiving v₀ ord` for `r ≤ 2 * m`. -/
theorem lt_stopLiving_iff (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r ≤ 2 * m) :
    r < stopLiving v₀ ord ↔ 2 ≤ #(runExplore d v₀ ord r).living := by
  rw [← not_le, stopLiving_le_iff v₀ ord hr]; omega

/-- The stopped living-stub martingale
$M_r = |L_{r \wedge \tau}| / ((2m - (r \wedge \tau))(2m - (r \wedge \tau) - 1))$. -/
noncomputable def livingMartingale (v₀ : V) (ord : StubOrder d m) (r : ℕ) : ℝ :=
  let u := min r (stopLiving v₀ ord)
  (#(runExplore d v₀ ord u).living : ℝ) / (((2 * m - u : ℕ) : ℝ) * ((2 * m - u - 1 : ℕ) : ℝ))

/-- `livingMartingale v₀ · r` depends only on the first `r` entries of `ord`. -/
theorem livingMartingale_prefix_dep (v₀ : V) (ord₁ ord₂ : StubOrder d m) {r : ℕ}
    (h : ∀ i : Fin (2 * m), i.val < r → ord₁ i = ord₂ i) :
    livingMartingale v₀ ord₁ r = livingMartingale v₀ ord₂ r := by
  rcases le_or_gt (2 * m) r with hr | hr
  · rw [show ord₁ = ord₂ from Equiv.ext fun i ↦ h i (lt_of_lt_of_le i.isLt hr)]
  · have hrun : ∀ k ≤ r, runExplore d v₀ ord₁ k = runExplore d v₀ ord₂ k := fun k hk ↦
      runExplore_congr_prefix v₀ ord₁ ord₂ fun i hi ↦ h i (lt_of_lt_of_le hi hk)
    have hmin : min r (stopLiving v₀ ord₁) = min r (stopLiving v₀ ord₂) := by
      by_cases h1 : stopLiving v₀ ord₁ ≤ r
      · have hle2 : stopLiving v₀ ord₂ ≤ stopLiving v₀ ord₁ := by
          rw [stopLiving_le_iff v₀ ord₂ (h1.trans hr.le), ← hrun _ h1]
          exact (stopLiving_le_iff v₀ ord₁ (h1.trans hr.le)).mp le_rfl
        have hle1 : stopLiving v₀ ord₁ ≤ stopLiving v₀ ord₂ := by
          rw [stopLiving_le_iff v₀ ord₁ ((hle2.trans h1).trans hr.le), hrun _ (hle2.trans h1)]
          exact (stopLiving_le_iff v₀ ord₂ ((hle2.trans h1).trans hr.le)).mp le_rfl
        rw [le_antisymm hle1 hle2]
      · have h2 : ¬ stopLiving v₀ ord₂ ≤ r := fun hle ↦ h1 (by
          rw [stopLiving_le_iff v₀ ord₁ hr.le, hrun r le_rfl]
          exact (stopLiving_le_iff v₀ ord₂ hr.le).mp hle)
        rw [min_eq_left (Nat.le_of_not_le h1), min_eq_left (Nat.le_of_not_le h2)]
    unfold livingMartingale; dsimp only; rw [hmin, hrun _ (min_le_left _ _)]

/-- At rank `0`, the stopped living-stub martingale equals `1 / (2 * m)` for `1 ≤ m`. -/
theorem livingMartingale_zero (hm1 : 1 ≤ m) (v₀ : V) (ord : StubOrder d m) :
    livingMartingale v₀ ord 0 = 1 / (2 * m : ℝ) := by
  have hm := degreeSequenceSum_of_stubOrder ord; have hn0 := nRem_zero hm v₀ ord
  have hI := runExplore_invariants hm v₀ ord (Nat.zero_le (2 * m))
  have hLne : (runExplore d v₀ ord 0).living.Nonempty := by
    by_contra hE
    rw [nRem_def, not_nonempty_iff_eq_empty.mp hE, card_empty] at hn0; split_ifs at hn0 <;> omega
  have hcard : #(runExplore d v₀ ord 0).living = 2 * m - 1 := by
    rw [nRem_def] at hn0; simp only [hI.2.1 hLne, ↓reduceIte] at hn0; omega
  unfold livingMartingale; dsimp only; rw [Nat.zero_min, hcard, Nat.sub_zero]
  have hne : ((2 * m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show ((2 * m : ℕ) : ℝ) = (2 * m : ℝ) by push_cast; rfl]; field_simp

/-- Exact one-step increment of `livingMartingale` for `u + 2 < 2 * m`. -/
theorem livingMartingale_step_eq (v₀ : V) (ord : StubOrder d m) {u : ℕ} (hu : u + 2 < 2 * m) :
    livingMartingale v₀ ord (u + 1) - livingMartingale v₀ ord u =
      if u < stopLiving v₀ ord then
        2 * ((#(runExplore d v₀ ord u).living : ℝ) / ((2 * m - u : ℕ) : ℝ) -
          (if ord ⟨u, by omega⟩ ∈ (runExplore d v₀ ord u).living then (1 : ℝ) else 0)) /
          (((2 * m - u - 1 : ℕ) : ℝ) * ((2 * m - u - 2 : ℕ) : ℝ))
      else 0 := by
  by_cases hlt : u < stopLiving v₀ ord
  · simp only [hlt, ↓reduceIte]
    have hge2 : 2 ≤ #(runExplore d v₀ ord u).living := (lt_stopLiving_iff v₀ ord (by omega)).mp hlt
    unfold livingMartingale; dsimp only
    rw [min_eq_left hlt, min_eq_left hlt.le, living_card_step v₀ ord (by omega : u < 2 * m)]
    simp only [show ¬ #(runExplore d v₀ ord u).living ≤ 1 by omega, ↓reduceIte]
    have ha : ((2 * m - u : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha1 : ((2 * m - u - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha2 : ((2 * m - u - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show 2 * m - (u + 1) - 1 = 2 * m - u - 2 by omega,
      show 2 * m - (u + 1) = 2 * m - u - 1 by omega]
    have hc1 : ((2 * m - u : ℕ) : ℝ) = ((2 * m - u - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega)
    have hc2 : ((2 * m - u - 1 : ℕ) : ℝ) = ((2 * m - u - 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega)
    split_ifs <;> [rw [Nat.cast_sub hge2]; skip] <;> (field_simp; rw [hc1, hc2]; ring)
  · simp only [hlt, ↓reduceIte]
    have hle : stopLiving v₀ ord ≤ u := Nat.le_of_not_lt hlt
    unfold livingMartingale; dsimp only
    rw [min_eq_right (hle.trans (Nat.le_succ u)), min_eq_right hle, sub_self]

/-- Martingale difference orthogonality: the one-step increment of `livingMartingale` is orthogonal
to every function depending only on the first `u` entries of `ord`. -/
theorem ordMean_livingMartingale_step (hm : degreeSequenceSum d = 2 * m) (v₀ : V) {u : ℕ}
    (hu : u + 2 < 2 * m) (G : StubOrder d m → ℝ)
    (hG : ∀ ord₁ ord₂, (∀ i : Fin (2 * m), i.val < u → ord₁ i = ord₂ i) → G ord₁ = G ord₂) :
    ordMean (fun ord ↦ G ord * (livingMartingale v₀ ord (u + 1) - livingMartingale v₀ ord u)) =
      0 := by
  let c : ℝ := 2 / (((2 * m - u - 1 : ℕ) : ℝ) * ((2 * m - u - 2 : ℕ) : ℝ))
  let G' : StubOrder d m → ℝ := fun ord ↦ if u < stopLiving v₀ ord then G ord * c else 0
  let S : StubOrder d m → Finset (Stub d) := fun ord ↦ (runExplore d v₀ ord u).living
  have hG' : ∀ ord₁ ord₂, (∀ i : Fin (2 * m), i.val < u → ord₁ i = ord₂ i) → G' ord₁ = G' ord₂ :=
    fun ord₁ ord₂ h ↦ by
      have hiff : u < stopLiving v₀ ord₁ ↔ u < stopLiving v₀ ord₂ := by
        rw [lt_stopLiving_iff v₀ ord₁ (by omega), lt_stopLiving_iff v₀ ord₂ (by omega),
          runExplore_congr_prefix v₀ ord₁ ord₂ h]
      dsimp only [G']; rw [hG ord₁ ord₂ h]; simp only [hiff]
  have hS : ∀ ord₁ ord₂, (∀ i : Fin (2 * m), i.val < u → ord₁ i = ord₂ i) → S ord₁ = S ord₂ :=
    fun ord₁ ord₂ h ↦ by dsimp only [S]; rw [runExplore_congr_prefix v₀ ord₁ ord₂ h]
  have hS_ge : ∀ ord, ∀ s ∈ S ord, u ≤ (ord.symm s).val := fun ord s hs ↦
    (runExplore_invariants hm v₀ ord (by omega : u ≤ 2 * m)).2.2.1 s hs
  rw [show (fun ord : StubOrder d m ↦
        G ord * (livingMartingale v₀ ord (u + 1) - livingMartingale v₀ ord u)) =
      fun ord ↦ G' ord * ((#(S ord) : ℝ) / ((2 * m - u : ℕ) : ℝ)) -
        G' ord * (if ord ⟨u, by omega⟩ ∈ S ord then (1 : ℝ) else 0) by
      ext ord; rw [livingMartingale_step_eq v₀ ord hu]; dsimp only [G', S, c]; split_ifs <;> ring,
    ordMean_sub, ordMean_prefix_indicator hm (by omega : u < 2 * m) G' S hG' hS hS_ge, sub_self]

/-- Constant expectation of the stopped living-stub martingale for `r + 2 ≤ 2 * m`. -/
theorem ordMean_livingMartingale (hm : degreeSequenceSum d = 2 * m) (hm1 : 1 ≤ m) (v₀ : V)
    {r : ℕ} (hr : r + 2 ≤ 2 * m) :
    ordMean (fun ord : StubOrder d m ↦ livingMartingale v₀ ord r) = 1 / (2 * m : ℝ) := by
  induction r with
  | zero => simp_rw [livingMartingale_zero hm1]; exact ordMean_const hm _
  | succ r ih =>
    rw [show (fun ord : StubOrder d m ↦ livingMartingale v₀ ord (r + 1)) =
        fun ord ↦ livingMartingale v₀ ord r +
          (1 : ℝ) * (livingMartingale v₀ ord (r + 1) - livingMartingale v₀ ord r) by ext; ring,
      ordMean_add, ih (by omega),
      ordMean_livingMartingale_step hm v₀ (by omega) (fun _ ↦ 1) (fun _ _ _ ↦ rfl), add_zero]

private theorem card_living_le_sub (v₀ : V) (ord : StubOrder d m) {u : ℕ} (hu : u ≤ 2 * m) :
    #(runExplore d v₀ ord u).living ≤ 2 * m - u := by
  have hI := runExplore_invariants (degreeSequenceSum_of_stubOrder ord) v₀ ord hu
  have hsub : (runExplore d v₀ ord u).living.image ord.symm ⊆
      univ.filter (fun x : Fin (2 * m) ↦ u ≤ x.val) := fun x hx ↦ by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx; exact mem_filter.mpr ⟨mem_univ _, hI.2.2.1 s hs⟩
  exact ((card_image_of_injective _ ord.symm.injective).symm.trans_le (card_le_card hsub)).trans_eq
    (by rw [← Fintype.card_subtype, card_fin_ge'])

/-- Deterministic step-size bound for the stopped living-stub martingale. -/
theorem livingMartingale_step_abs_le (v₀ : V) (ord : StubOrder d m) {u : ℕ} (hu : u + 2 < 2 * m) :
    |livingMartingale v₀ ord (u + 1) - livingMartingale v₀ ord u| ≤
      2 / (((2 * m - u - 1 : ℕ) : ℝ) * ((2 * m - u - 2 : ℕ) : ℝ)) := by
  rw [livingMartingale_step_eq v₀ ord hu]
  by_cases hlt : u < stopLiving v₀ ord
  · simp only [hlt, ↓reduceIte]
    have hden_pos : 0 < (((2 * m - u - 1 : ℕ) : ℝ) * ((2 * m - u - 2 : ℕ) : ℝ)) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hp0 : 0 ≤ (#(runExplore d v₀ ord u).living : ℝ) / ((2 * m - u : ℕ) : ℝ) := by positivity
    have hp1 : (#(runExplore d v₀ ord u).living : ℝ) / ((2 * m - u : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by omega))).mpr
        (Nat.cast_le.mpr (card_living_le_sub v₀ ord (by omega)))
    have hdiff_le : |(#(runExplore d v₀ ord u).living : ℝ) / ((2 * m - u : ℕ) : ℝ) -
        (if ord ⟨u, by omega⟩ ∈ (runExplore d v₀ ord u).living then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  · simp only [hlt, ↓reduceIte, abs_zero]; positivity

private theorem ordMean_livingMartingale_sq_diff (hm : degreeSequenceSum d = 2 * m) (v₀ : V)
    {r : ℕ} (hr : r + 2 ≤ 2 * m) :
    ordMean (fun ord : StubOrder d m ↦
        (livingMartingale v₀ ord r - livingMartingale v₀ ord 0) ^ 2) =
      ∑ u ∈ range r, ordMean (fun ord : StubOrder d m ↦
        (livingMartingale v₀ ord (u + 1) - livingMartingale v₀ ord u) ^ 2) := by
  induction r with
  | zero =>
    simp_rw [sub_self, zero_pow (by norm_num : 2 ≠ 0)]; rw [ordMean_const hm, sum_range_zero]
  | succ r ih =>
    have hG : ∀ ord₁ ord₂ : StubOrder d m, (∀ i : Fin (2 * m), i.val < r → ord₁ i = ord₂ i) →
        2 * (livingMartingale v₀ ord₁ r - livingMartingale v₀ ord₁ 0) =
          2 * (livingMartingale v₀ ord₂ r - livingMartingale v₀ ord₂ 0) := fun ord₁ ord₂ h ↦ by
      rw [livingMartingale_prefix_dep v₀ ord₁ ord₂ h,
        livingMartingale_prefix_dep v₀ ord₁ ord₂ (fun i hi ↦ absurd hi (Nat.not_lt_zero i.val))]
    rw [show (fun ord : StubOrder d m ↦
          (livingMartingale v₀ ord (r + 1) - livingMartingale v₀ ord 0) ^ 2) =
        fun ord ↦ (livingMartingale v₀ ord r - livingMartingale v₀ ord 0) ^ 2 +
          (2 * (livingMartingale v₀ ord r - livingMartingale v₀ ord 0)) *
            (livingMartingale v₀ ord (r + 1) - livingMartingale v₀ ord r) +
          (livingMartingale v₀ ord (r + 1) - livingMartingale v₀ ord r) ^ 2 by ext; ring,
      ordMean_add, ordMean_add, ih (by omega),
      ordMean_livingMartingale_step hm v₀ (by omega) _ hG, add_zero, sum_range_succ]

/-- Variance bound for the stopped living-stub martingale:
$\mathrm{Var}(M_r) \le 4 / (2m - r - 1)^3$ for $r + 2 \le 2m$. -/
theorem ordVar_livingMartingale_le (hm : degreeSequenceSum d = 2 * m) (hm1 : 1 ≤ m) (v₀ : V)
    {r : ℕ} (hr : r + 2 ≤ 2 * m) :
    ordVar (fun ord : StubOrder d m ↦ livingMartingale v₀ ord r) ≤
      4 / ((2 * m - r - 1 : ℕ) : ℝ) ^ 3 := by
  rw [ordVar_def, ordMean_livingMartingale hm hm1 v₀ hr,
    show (fun ord : StubOrder d m ↦ (livingMartingale v₀ ord r - 1 / (2 * m : ℝ)) ^ 2) =
      fun ord ↦ (livingMartingale v₀ ord r - livingMartingale v₀ ord 0) ^ 2 by
      ext ord; rw [livingMartingale_zero hm1],
    ordMean_livingMartingale_sq_diff hm v₀ hr]
  set a : ℕ := 2 * m - r - 1; have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : ℕ → ℝ := fun u ↦ 1 / ((2 * m - u - 1 : ℕ) : ℝ)
  have hstep : ∀ u ∈ range r,
      ordMean (fun ord : StubOrder d m ↦
        (livingMartingale v₀ ord (u + 1) - livingMartingale v₀ ord u) ^ 2) ≤
      (4 / (a : ℝ) ^ 2) * (f (u + 1) - f u) := fun u hu ↦ by
    have hur : u < r := mem_range.mp hu
    have hk_pos : (0 : ℝ) < ((2 * m - u - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((2 * m - u - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    set D : ℝ := ((2 * m - u - 1 : ℕ) : ℝ) * ((2 * m - u - 2 : ℕ) : ℝ)
    have hmean_le : ordMean (fun ord : StubOrder d m ↦
          (livingMartingale v₀ ord (u + 1) - livingMartingale v₀ ord u) ^ 2) ≤ 4 / D ^ 2 :=
      (ordMean_le_ordMean (Y := fun _ ↦ (2 / D) ^ 2) fun ord ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (livingMartingale_step_abs_le v₀ ord (by omega)) 2).trans_eq
        (by rw [ordMean_const hm]; ring)
    have hc : ((2 * m - u - 1 : ℕ) : ℝ) = ((2 * m - u - 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega)
    have hdiff : f (u + 1) - f u = 1 / D := by
      dsimp only [f, D]; rw [show 2 * m - (u + 1) - 1 =
        2 * m - u - 2 by omega]; field_simp; linarith
    have hinv : 1 / D ≤ 1 / (a : ℝ) ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos ha_pos) (by
      rw [sq]; exact mul_le_mul (Nat.cast_le.mpr (by omega)) (Nat.cast_le.mpr (by omega))
        ha_pos.le hk1_pos.le)
    rw [hdiff]; exact hmean_le.trans (by
      rw [show 4 / D ^ 2 = 4 * (1 / D) * (1 / D) by ring,
        show (4 / (a : ℝ) ^ 2) * (1 / D) = 4 * (1 / (a : ℝ) ^ 2) * (1 / D) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by norm_num))
        (by positivity))
  exact (((sum_le_sum hstep).trans_eq (by rw [← mul_sum, sum_range_sub])).trans
    (mul_le_mul_of_nonneg_left
      (show f r - f 0 ≤ f r by linarith [show 0 ≤ f 0 by dsimp only [f]; positivity])
      (by positivity))).trans_eq (by dsimp only [f, a]; ring)

/-- The remaining stub count `nRem` stays within `2` of the rescaled stopped martingale
$(2m - r)(2m - r - 1) M_r$ for every $r + 2 \le 2m$. -/
theorem nRem_sub_scaled_martingale_abs_le (v₀ : V) (ord : StubOrder d m)
    {r : ℕ} (hr : r + 2 ≤ 2 * m) :
    |(nRem (runExplore d v₀ ord r) : ℝ) -
      ((2 * m - r : ℕ) : ℝ) * ((2 * m - r - 1 : ℕ) : ℝ) * livingMartingale v₀ ord r| ≤ 2 := by
  by_cases hlt : r < stopLiving v₀ ord
  · unfold livingMartingale; dsimp only; rw [min_eq_left hlt.le]
    have hden : ((2 * m - r : ℕ) : ℝ) * ((2 * m - r - 1 : ℕ) : ℝ) ≠ 0 :=
      (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))).ne'
    rw [mul_div_cancel₀ _ hden, nRem_def, Nat.cast_add]; split_ifs <;> norm_num
  · have hle : stopLiving v₀ ord ≤ r := Nat.le_of_not_lt hlt
    have hu_le := (stopLiving_mem v₀ ord).2
    have hr_le : #(runExplore d v₀ ord r).living ≤ 1 := (stopLiving_le_iff v₀ ord (by omega)).mp hle
    have hnRem_le : (nRem (runExplore d v₀ ord r) : ℝ) ≤ 2 := by
      rw [nRem_def]; exact_mod_cast (by split_ifs <;> omega : #(runExplore d v₀ ord r).living +
        (if (runExplore d v₀ ord r).inHand.isSome then 1 else 0) ≤ 2)
    have hscaled_nn : 0 ≤ ((2 * m - r : ℕ) : ℝ) * ((2 * m - r - 1 : ℕ) : ℝ) *
        livingMartingale v₀ ord r := by unfold livingMartingale; dsimp only; positivity
    have hscaled_le : ((2 * m - r : ℕ) : ℝ) * ((2 * m - r - 1 : ℕ) : ℝ) *
        livingMartingale v₀ ord r ≤ 1 := by
      unfold livingMartingale; dsimp only; rw [min_eq_right hle, mul_div_assoc',
        div_le_one (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))]
      exact (mul_le_of_le_one_right (by positivity) (by exact_mod_cast hu_le)).trans
        (mul_le_mul (Nat.cast_le.mpr (by omega)) (Nat.cast_le.mpr (by omega))
          (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (nRem (runExplore d v₀ ord r))]

private theorem ordVar_const_mul (c : ℝ) (X : StubOrder d m → ℝ) :
    ordVar (fun ord ↦ c * X ord) = c ^ 2 * ordVar X := by
  rw [ordVar_def, ordVar_def, ordMean_const_mul,
    show (fun ord : StubOrder d m ↦ (c * X ord - c * ordMean X) ^ 2) =
      fun ord ↦ c ^ 2 * (X ord - ordMean X) ^ 2 by ext; ring, ordMean_const_mul]

/-- Chebyshev concentration inequality for the remaining stub count `nRem` at any rank
$r + 2 \le 2m$. -/
theorem ordProb_nRem_chebyshev (hm : degreeSequenceSum d = 2 * m) (hm1 : 1 ≤ m) (v₀ : V)
    {r : ℕ} (hr : r + 2 ≤ 2 * m) {ε : ℝ} (hε : 0 < ε)
    [DecidablePred (fun ord : StubOrder d m ↦
      ε + 2 ≤ |(nRem (runExplore d v₀ ord r) : ℝ) -
        ((2 * m - r : ℕ) : ℝ) * ((2 * m - r - 1 : ℕ) : ℝ) / (2 * m : ℝ)|)] :
    ordProb (d := d) (m := m) (fun ord ↦
        ε + 2 ≤ |(nRem (runExplore d v₀ ord r) : ℝ) -
          ((2 * m - r : ℕ) : ℝ) * ((2 * m - r - 1 : ℕ) : ℝ) / (2 * m : ℝ)|) ≤
      (16 * (m : ℝ)) / ε ^ 2 := by
  classical
  let c : ℝ := ((2 * m - r : ℕ) : ℝ) * ((2 * m - r - 1 : ℕ) : ℝ)
  let X : StubOrder d m → ℝ := fun ord ↦ c * livingMartingale v₀ ord r
  have hmean : ordMean X = c / (2 * m : ℝ) := by
    dsimp only [X]; rw [ordMean_const_mul, ordMean_livingMartingale hm hm1 v₀ hr]; ring
  refine (ordProb_mono (Q := fun ord ↦ ε ≤ |X ord - ordMean X|) fun ord h ↦ by
      rw [hmean]; linarith [abs_sub_le (nRem (runExplore d v₀ ord r) : ℝ) (X ord) (c / (2 * m : ℝ)),
        nRem_sub_scaled_martingale_abs_le v₀ ord hr]).trans
    ((ordProb_chebyshev X hε).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε)))
  have hb_pos : (0 : ℝ) < ((2 * m - r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvarX : ordVar X ≤ 4 * ((2 * m - r : ℕ) : ℝ) ^ 2 / ((2 * m - r - 1 : ℕ) : ℝ) := by
    dsimp only [X]; rw [ordVar_const_mul]
    exact (mul_le_mul_of_nonneg_left (ordVar_livingMartingale_le hm hm1 v₀ hr)
      (sq_nonneg c)).trans_eq (by dsimp only [c]; field_simp)
  refine hvarX.trans ((div_le_iff₀ hb_pos).mpr ?_)
  have : ((2 * m - r : ℕ) : ℝ) ≤ 2 * ((2 * m - r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have : ((2 * m - r : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega)
  nlinarith [Nat.cast_nonneg (α := ℝ) (2 * m - r)]

/-- Normalized single-point concentration bound for `nRem / |V|` around
`((2 * m) / |V|) * ((2 * m - r) / (2 * m))^2` valid for every rank $r \le 2m$. -/
theorem ordProb_nRem_div_card_le (hm : degreeSequenceSum d = 2 * m) (hm1 : 1 ≤ m) (v₀ : V)
    {r : ℕ} (hr : r ≤ 2 * m) {ε : ℝ} (hε : 0 < ε)
    [DecidablePred (fun ord : StubOrder d m ↦
      ε + 3 / (Fintype.card V : ℝ) ≤
        |(nRem (runExplore d v₀ ord r) : ℝ) / (Fintype.card V : ℝ) -
          ((degreeSequenceSum d : ℝ) / (Fintype.card V : ℝ)) *
            (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2|)] :
    ordProb (d := d) (m := m) (fun ord ↦
        ε + 3 / (Fintype.card V : ℝ) ≤
          |(nRem (runExplore d v₀ ord r) : ℝ) / (Fintype.card V : ℝ) -
            ((degreeSequenceSum d : ℝ) / (Fintype.card V : ℝ)) *
              (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2|) ≤
      (16 * (m : ℝ)) / (ε ^ 2 * (Fintype.card V : ℝ) ^ 2) := by
  classical
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr <| by
    by_contra hE; have : IsEmpty V := not_nonempty_iff.mp hE
    have h0 : degreeSequenceSum d = 0 := by rw [degreeSequenceSum_def]; simp
    omega)
  have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have hhm : (degreeSequenceSum d : ℝ) = (2 * m : ℝ) := by exact_mod_cast hm
  let n : ℝ := (Fintype.card V : ℝ); have hn_ne : n ≠ 0 := hVpos.ne'
  by_cases hr2 : r + 2 ≤ 2 * m
  · refine (ordProb_mono (Q := fun ord : StubOrder d m ↦
        ε * n + 2 ≤ |(nRem (runExplore d v₀ ord r) : ℝ) -
          ((2 * m - r : ℕ) : ℝ) * ((2 * m - r - 1 : ℕ) : ℝ) / (2 * m : ℝ)|)
      fun ord h ↦ ?_).trans
      ((ordProb_nRem_chebyshev hm hm1 v₀ hr2 (mul_pos hε hVpos)).trans_eq (by ring))
    have hmul : ε * n + 3 ≤ |(nRem (runExplore d v₀ ord r) : ℝ) -
        ((2 * m - r : ℕ) : ℝ) ^ 2 / (2 * m : ℝ)| := by
      have h1 : (ε + 3 / n) * n ≤ |((nRem (runExplore d v₀ ord r) : ℝ) / n -
          ((degreeSequenceSum d : ℝ) / n) * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2) * n| := by
        rw [abs_mul, abs_of_pos hVpos]; exact mul_le_mul_of_nonneg_right h hVpos.le
      rw [add_mul, div_mul_cancel₀ _ hn_ne, hhm, sub_mul, div_mul_cancel₀ _ hn_ne,
        mul_right_comm, div_mul_cancel₀ _ hn_ne] at h1
      exact h1.trans_eq (congrArg abs (by field_simp))
    have hgap : |((2 * m - r : ℕ) : ℝ) ^ 2 / (2 * m : ℝ) -
        ((2 * m - r : ℕ) : ℝ) * ((2 * m - r - 1 : ℕ) : ℝ) / (2 * m : ℝ)| ≤ 1 := by
      have hc : ((2 * m - r : ℕ) : ℝ) = ((2 * m - r - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega)
      rw [show ((2 * m - r : ℕ) : ℝ) ^ 2 / (2 * m : ℝ) -
          ((2 * m - r : ℕ) : ℝ) * ((2 * m - r - 1 : ℕ) : ℝ) / (2 * m : ℝ) =
          ((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ) by rw [← sub_div, hc]; ring,
        abs_of_nonneg (by positivity), div_le_one h2m_pos]
      exact_mod_cast Nat.sub_le (2 * m) r
    have htri := abs_sub_le (nRem (runExplore d v₀ ord r) : ℝ)
      (((2 * m - r : ℕ) : ℝ) * ((2 * m - r - 1 : ℕ) : ℝ) / (2 * m : ℝ))
      (((2 * m - r : ℕ) : ℝ) ^ 2 / (2 * m : ℝ))
    rw [abs_sub_comm (((2 * m - r : ℕ) : ℝ) * ((2 * m - r - 1 : ℕ) : ℝ) / (2 * m : ℝ))] at htri
    linarith
  · rw [ordProb_def, filter_eq_empty_iff.mpr fun ord _ h ↦ ?_, card_empty, Nat.cast_zero, zero_div]
    · positivity
    · have hL : #(runExplore d v₀ ord r).living ≤ 1 :=
      (card_living_le_sub v₀ ord hr).trans (by omega)
      have hnRem : (nRem (runExplore d v₀ ord r) : ℝ) / n ≤ 2 / n := div_le_div_of_nonneg_right (by
        rw [nRem_def]; exact_mod_cast (by split_ifs <;> omega : #(runExplore d v₀ ord r).living +
          (if (runExplore d v₀ ord r).inHand.isSome then 1 else 0) ≤ 2)) hVpos.le
      have hs_le : ((degreeSequenceSum d : ℝ) / n) *
          (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2 ≤ 2 / n := by
        rw [hhm, show (2 * m : ℝ) / n * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2 =
            ((2 * m - r : ℕ) : ℝ) ^ 2 / ((2 * m : ℝ) * n) by field_simp,
          div_le_div_iff₀ (mul_pos h2m_pos hVpos) hVpos]
        have : ((2 * m - r : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega)
        have : ((2 * m - r : ℕ) : ℝ) ^ 2 ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * m - r)]
        have : (1 : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast (by omega)
        nlinarith
      have hnn1 : 0 ≤ (nRem (runExplore d v₀ ord r) : ℝ) / n := by positivity
      have hnn2 : 0 ≤ ((degreeSequenceSum d : ℝ) / n) *
          (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2 := by positivity
      have habs : |(nRem (runExplore d v₀ ord r) : ℝ) / n -
          ((degreeSequenceSum d : ℝ) / n) * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2| ≤ 2 / n :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [div_lt_div_of_pos_right (by norm_num : (2 : ℝ) < 3) hVpos]

end LivingMartingale

/-! ### 3. Uniform-in-Rank Grid Concentration for `unpertActive` -/

section UniformGrid

private theorem abs_pow_sub_pow_le {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : ℕ) : |s ^ j - t ^ j| ≤ (j : ℝ) * |s - t| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show s ^ (j + 1) - t ^ (j + 1) = s * (s ^ j - t ^ j) + (s - t) * t ^ j by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (pow_nonneg ht0 j)]
    exact (add_le_add (mul_le_mul hs1 ih (abs_nonneg _) zero_le_one)
      (mul_le_mul_of_nonneg_left (pow_le_one₀ ht0 ht1) (abs_nonneg _))).trans_eq
      (by push_cast; ring)

private theorem exists_pgf_deriv_modulus (p : PMF ℕ)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → |s - t| ≤ 2 / (K : ℝ) →
        |(∑' j : ℕ, (j : ℝ) * (p j).toReal) * s ^ 2 -
            (∑' j : ℕ, (j : ℝ) * (p j).toReal) * t ^ 2| < ε / 4 ∧
        |(∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ j) -
            (∑' j : ℕ, (j : ℝ) * (p j).toReal * t ^ j)| < ε / 4 := by
  let μ := ∑' j : ℕ, (j : ℝ) * (p j).toReal; have hμ_nn : 0 ≤ μ := tsum_nonneg fun _ ↦ by positivity
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hmean.hasSum.tendsto_sum_nat (ε / 16) (by linarith)
  have htail : (∑' k : ℕ, ((k + J : ℕ) : ℝ) * (p (k + J)).toReal) < ε / 16 := by
    have hdist := hJ J le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
      (hmean.sum_le_tsum (range J) fun _ _ ↦ by positivity))] at hdist
    linarith [hmean.sum_add_tsum_nat_add J]
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (16 * (μ * ((J : ℝ) + 2)) / ε)
  let K := max K₀ 2; have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKlt : 16 * (μ * ((J : ℝ) + 2)) < (K : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hK₀.trans_le (Nat.cast_le.mpr (le_max_left K₀ 2)))
  refine ⟨K, le_max_right K₀ 2, fun s t hs0 hs1 ht0 ht1 hst ↦ ⟨?_, ?_⟩⟩
  · rw [show μ * s ^ 2 - μ * t ^ 2 = μ * (s + t) * (s - t) by ring,
      abs_mul, abs_mul, abs_of_nonneg hμ_nn, abs_of_nonneg (by linarith)]
    have hmul : μ * (s + t) * |s - t| ≤ 4 * μ / (K : ℝ) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : s + t ≤ 2) hμ_nn) hst
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact hmul.trans_lt ((div_lt_iff₀ hKpos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) J]))
  · have hsum : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal * x ^ j) :=
      fun x hx0 hx1 ↦ hmean.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun _ ↦ mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx0 hx1))
    have hsum_s := hsum s hs0 hs1; have hsum_t := hsum t ht0 ht1
    rw [← hsum_s.sum_add_tsum_nat_add J, ← hsum_t.sum_add_tsum_nat_add J]
    set HS := ∑ j ∈ range J, (j : ℝ) * (p j).toReal * s ^ j
    set HT := ∑ j ∈ range J, (j : ℝ) * (p j).toReal * t ^ j
    set TS := ∑' k : ℕ, ((k + J : ℕ) : ℝ) * (p (k + J)).toReal * s ^ (k + J)
    set TT := ∑' k : ℕ, ((k + J : ℕ) : ℝ) * (p (k + J)).toReal * t ^ (k + J)
    have hH : |HS - HT| < ε / 8 := by
      rw [show HS - HT = ∑ j ∈ range J, (j : ℝ) * (p j).toReal * (s ^ j - t ^ j) by
        dsimp only [HS, HT]; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring]
      refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum
        (g := fun j : ℕ ↦ (j : ℝ) * (p j).toReal * ((J : ℝ) * (2 / (K : ℝ)))) fun j hj ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((abs_pow_sub_pow_le hs0 hs1 ht0 ht1 j).trans
          (mul_le_mul (Nat.cast_le.mpr (mem_range.mp hj).le) hst (abs_nonneg _)
            (Nat.cast_nonneg _))) (by positivity)).trans_lt ?_)
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (hmean.sum_le_tsum (range J) fun _ _ ↦ by positivity)
        (by positivity)).trans_lt (by
          rw [show μ * ((J : ℝ) * (2 / (K : ℝ))) = 2 * μ * (J : ℝ) / (K : ℝ) by ring,
            div_lt_iff₀ hKpos]; nlinarith)
    have hTle : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal * x ^ j) →
        (∑' k : ℕ, ((k + J : ℕ) : ℝ) * (p (k + J)).toReal * x ^ (k + J)) ≤
          ∑' k : ℕ, ((k + J : ℕ) : ℝ) * (p (k + J)).toReal := fun hx0 hx1 hsx ↦
      (hsx.comp_injective (add_left_injective J)).tsum_le_tsum
        (fun _ ↦ mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx0 hx1))
        (hmean.comp_injective (add_left_injective J))
    have hT : |TS - TT| < ε / 8 := abs_lt.mpr ⟨by
      linarith [hTle ht0 ht1 hsum_t, show 0 ≤ TS from tsum_nonneg fun _ ↦ by positivity], by
      linarith [hTle hs0 hs1 hsum_s, show 0 ≤ TT from tsum_nonneg fun _ ↦ by positivity]⟩
    rw [show HS + TS - (HT + TT) = (HS - HT) + (TS - TT) by ring]
    exact (abs_add_le _ _).trans_lt (by linarith)

private theorem grid_interval_exists {N K : ℕ} (hK : 0 < K) {r : ℕ} (hr : r ≤ N) :
    ∃ i < K, i * N / K ≤ r ∧ r ≤ (i + 1) * N / K := by
  let S := (range K).filter fun i ↦ i * N / K ≤ r
  have hS : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hK, by simp⟩⟩
  set i := S.max' hS; have hi_mem := mem_filter.mp (max'_mem S hS)
  have hiK : i < K := mem_range.mp hi_mem.1
  refine ⟨i, hiK, hi_mem.2, ?_⟩
  by_cases hlast : i + 1 = K
  · rw [hlast, Nat.mul_div_cancel_left N hK]; exact hr
  · by_contra hlt; push Not at hlt
    have := le_max' S (i + 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), hlt.le⟩); omega

private theorem grid_step_le {N K : ℕ} (hK : 0 < K) (i : ℕ) :
    (i + 1) * N / K - i * N / K ≤ N / K + 1 := by
  have := Nat.div_add_mod (i * N) K; have := Nat.mod_lt (i * N) hK
  have := Nat.div_add_mod N K; have := Nat.mod_lt N hK
  have hlt : (i + 1) * N < (i * N / K + N / K + 2) * K := by
    have : (i + 1) * N = i * N + N := by ring
    nlinarith
  exact Nat.sub_le_of_le_add (by linarith [(Nat.div_lt_iff_lt_mul hK).mpr hlt])

private theorem uniform_grid_sandwich {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} {m K : ℕ} (hK : 0 < K) (hK_le : K ≤ 2 * m) (hVpos : (0 : ℝ) < (Fintype.card V : ℝ))
    {f₁ f₂ : ℝ → ℝ} {ε : ℝ}
    (hmod : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → |s - t| ≤ 2 / (K : ℝ) →
      |f₁ s - f₁ t| < ε / 4 ∧ |f₂ s - f₂ t| < ε / 4)
    (v₀ : V) (ord : StubOrder d m)
    (hgrid : ∀ i ∈ range (K + 1),
      |(nRem (runExplore d v₀ ord (i * (2 * m) / K)) : ℝ) / (Fintype.card V : ℝ) -
        f₁ (((2 * m - i * (2 * m) / K : ℕ) : ℝ) / (2 * m : ℝ))| < ε / 4 ∧
      |(unpertStubCount ord (i * (2 * m) / K) : ℝ) / (Fintype.card V : ℝ) -
        f₂ (((2 * m - i * (2 * m) / K : ℕ) : ℝ) / (2 * m : ℝ))| < ε / 4)
    {r : ℕ} (hr : r ≤ 2 * m) :
    |(unpertActive v₀ ord r : ℝ) / (Fintype.card V : ℝ) -
      (f₁ (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) -
        f₂ (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)))| < ε := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hm_pos : 0 < m := by omega
  have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  let n : ℝ := (Fintype.card V : ℝ); let s : ℕ → ℝ := fun u ↦ ((2 * m - u : ℕ) : ℝ) / (2 * m : ℝ)
  obtain ⟨i, hiK, hlo, hhi⟩ := grid_interval_exists (N := 2 * m) hK hr
  let g₀ := i * (2 * m) / K; let g₁ := (i + 1) * (2 * m) / K
  have hgle : ∀ j ≤ K, j * (2 * m) / K ≤ 2 * m := fun j hj ↦
    (Nat.div_le_div_right (Nat.mul_le_mul_right (2 * m) hj)).trans_eq (Nat.mul_div_cancel_left _ hK)
  have hg₀_le := hgle i hiK.le; have hg₁_le := hgle (i + 1) hiK
  have hs_bnd : ∀ u ≤ 2 * m, 0 ≤ s u ∧ s u ≤ 1 := fun u _ ↦
    ⟨by dsimp only [s]; positivity, (div_le_one h2m_pos).mpr (by exact_mod_cast Nat.sub_le _ u)⟩
  have hstep_s : s g₀ - s g₁ ≤ 2 / (K : ℝ) := by
    rw [show s g₀ - s g₁ = ((g₁ - g₀ : ℕ) : ℝ) / (2 * m : ℝ) by
      dsimp only [s]; rw [← sub_div]; congr 1
      rw [Nat.cast_sub (hlo.trans hhi), Nat.cast_sub hg₀_le, Nat.cast_sub hg₁_le]; ring,
      div_le_iff₀ h2m_pos]
    have hdiv : ((2 * m / K : ℕ) : ℝ) ≤ (2 * m : ℝ) / (K : ℝ) :=
      (le_div_iff₀ hKpos).mpr (by exact_mod_cast Nat.div_mul_le_self (2 * m) K)
    have hdiff : ((g₁ - g₀ : ℕ) : ℝ) ≤ ((2 * m / K : ℕ) : ℝ) + 1 := by
      exact_mod_cast grid_step_le (N := 2 * m) hK i
    have h1 : (1 : ℝ) ≤ (2 * m : ℝ) / (K : ℝ) := (one_le_div hKpos).mpr (by exact_mod_cast hK_le)
    linarith [show 2 / (K : ℝ) * (2 * m : ℝ) =
      (2 * m : ℝ) / (K : ℝ) + (2 * m : ℝ) / (K : ℝ) by ring]
  have hs1 : s r ≤ s g₀ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) h2m_pos.le
  have hs2 : s g₁ ≤ s r := div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) h2m_pos.le
  have hm1 := hmod (s g₀) (s r) (hs_bnd _ hg₀_le).1 (hs_bnd _ hg₀_le).2 (hs_bnd r hr).1
    (hs_bnd r hr).2 (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hm2 := hmod (s g₁) (s r) (hs_bnd _ hg₁_le).1 (hs_bnd _ hg₁_le).2 (hs_bnd r hr).1
    (hs_bnd r hr).2 (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
  have hgi := hgrid i (mem_range.mpr (by omega)); have hgi1 :=
    hgrid (i + 1) (mem_range.mpr (by omega))
  have hdiv_le : ∀ {a b : ℕ}, a ≤ b → (a : ℝ) / n ≤ (b : ℝ) / n := fun h ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hVpos.le
  change |(unpertActive v₀ ord r : ℝ) / n - (f₁ (s r) - f₂ (s r))| < ε
  rw [unpertActive_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_div, abs_lt]
  constructor <;>
    linarith [hdiv_le (nRem_antitone v₀ ord hlo), hdiv_le (nRem_antitone v₀ ord hhi),
      hdiv_le (unpertStubCount_antitone ord hlo), hdiv_le (unpertStubCount_antitone ord hhi),
      (abs_lt.mp hgi.1).1, (abs_lt.mp hgi.1).2, (abs_lt.mp hgi.2).1, (abs_lt.mp hgi.2).2,
      (abs_lt.mp hgi1.1).1, (abs_lt.mp hgi1.1).2, (abs_lt.mp hgi1.2).1, (abs_lt.mp hgi1.2).2,
      (abs_lt.mp hm1.1).1, (abs_lt.mp hm1.1).2, (abs_lt.mp hm1.2).1, (abs_lt.mp hm1.2).2,
      (abs_lt.mp hm2.1).1, (abs_lt.mp hm2.1).2, (abs_lt.mp hm2.2).1, (abs_lt.mp hm2.2).2]

/-- Uniform-in-rank concentration of the normalized unperturbed active-stub process
`unpertActive v₀ ord r / |V|` around its deterministic PGF limit curve
$\mu s^2 - \sum_j j p_j s^j$ where $s = (2m - r)/(2m)$. -/
theorem ordProb_uniform_unpertActive (p : PMF ℕ)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hp1 : 0 < p 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (M : ℕ) (η : ℝ) (N₀ : ℕ), 0 < η ∧
      ∀ {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ} {m : ℕ},
        N₀ ≤ Fintype.card V → degreeSequenceSum d = 2 * m →
        (∀ j < M,
          |(#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / (Fintype.card V : ℝ) -
            (p j).toReal| < η) →
        |(degreeSequenceSum d : ℝ) / (Fintype.card V : ℝ) -
          ∑' j : ℕ, (j : ℝ) * (p j).toReal| < η →
        (maxDeg d : ℝ) / (Fintype.card V : ℝ) < η →
        ∀ (v₀ : V)
          [DecidablePred (fun ord : StubOrder d m ↦
            ∃ r ≤ 2 * m,
              ε ≤ |(unpertActive v₀ ord r : ℝ) / (Fintype.card V : ℝ) -
                ((∑' j : ℕ, (j : ℝ) * (p j).toReal) *
                    (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2 -
                  ∑' j : ℕ, (j : ℝ) * (p j).toReal *
                    (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j)|)],
          ordProb (d := d) (m := m) (fun ord ↦
            ∃ r ≤ 2 * m,
              ε ≤ |(unpertActive v₀ ord r : ℝ) / (Fintype.card V : ℝ) -
                ((∑' j : ℕ, (j : ℝ) * (p j).toReal) *
                    (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2 -
                  ∑' j : ℕ, (j : ℝ) * (p j).toReal *
                    (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j)|) < δ := by
  classical
  let μ := ∑' j : ℕ, (j : ℝ) * (p j).toReal
  have hμ_pos : 0 < μ := (by simpa using ENNReal.toReal_pos hp1.ne' (p.apply_ne_top 1) :
    0 < (1 : ℕ) * (p 1).toReal).trans_le (hmean.le_tsum 1 fun _ _ ↦ by positivity)
  obtain ⟨K, hK2, hmod⟩ := exists_pgf_deriv_modulus p hmean hε
  obtain ⟨M_a, η_a, N_a, hη_a, happrox⟩ := approx_unpertStubMean p hmean (by linarith : 0 < ε / 8)
  let η₁ := δ * (ε / 8) ^ 2 / (4 * μ * ((K : ℝ) + 1))
  let η := min η_a (min (μ / 2) (min (ε / 16) η₁))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (K : ℝ) / μ); obtain ⟨N₂, hN₂⟩ := exists_nat_gt (48 / ε)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (32 * μ * ((K : ℝ) + 1) / (δ * (ε / 8) ^ 2))
  refine ⟨M_a, η, max (max N_a 1) (max N₁ (max N₂ N₃)),
    lt_min hη_a (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    fun {V} _ _ {d} {m} hN hm hdeg hsum hmax v₀ instP ↦ ?_⟩
  have hNa : N_a ≤ Fintype.card V := (by omega)
  have hV1 : 1 ≤ Fintype.card V := (by omega)
  have hN1 : N₁ ≤ Fintype.card V := (by omega)
  have hN2 : N₂ ≤ Fintype.card V := (by omega)
  have hN3 : N₃ ≤ Fintype.card V := (by omega)
  let n : ℝ := (Fintype.card V : ℝ); have hVpos : (0 : ℝ) < n := Nat.cast_pos.mpr hV1
  have hη_a' : η ≤ η_a := min_le_left _ _
  have hη_μ : η ≤ μ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_ε : η ≤ ε / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_1 : η ≤ η₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hhm : (degreeSequenceSum d : ℝ) = (2 * m : ℝ) := by exact_mod_cast hm
  have h2m_lb : (μ / 2) * n < (2 * m : ℝ) :=
    (lt_div_iff₀ hVpos).mp (by rw [← hhm]; linarith [(abs_lt.mp (hsum.trans_le hη_μ)).1])
  have h2m_ub : (2 * m : ℝ) < 2 * μ * n :=
    (div_lt_iff₀ hVpos).mp (by rw [← hhm]; linarith [(abs_lt.mp (hsum.trans_le hη_μ)).2])
  have hK_le_2m : K ≤ 2 * m := Nat.le_of_lt (by
    exact_mod_cast (by linarith [(div_lt_iff₀ hμ_pos).mp (hN₁.trans_le (Nat.cast_le.mpr hN1))] :
      (K : ℝ) < (2 * m : ℝ)))
  have hm1 : 1 ≤ m := by omega
  let s : ℕ → ℝ := fun u ↦ ((2 * m - u : ℕ) : ℝ) / (2 * m : ℝ)
  let badA : ℕ → StubOrder d m → Prop := fun i ord ↦
    ε / 4 ≤ |(nRem (runExplore d v₀ ord (i * (2 * m) / K)) : ℝ) / n - μ * (s (i * (2 * m) / K)) ^ 2|
  let badB : ℕ → StubOrder d m → Prop := fun i ord ↦
    ε / 4 ≤ |(unpertStubCount ord (i * (2 * m) / K) : ℝ) / n -
      ∑' j : ℕ, (j : ℝ) * (p j).toReal * (s (i * (2 * m) / K)) ^ j|
  have hgrid_le : ∀ i ≤ K, i * (2 * m) / K ≤ 2 * m := fun i hi ↦
    (Nat.div_le_div_right (Nat.mul_le_mul_right (2 * m) hi)).trans_eq
      (Nat.mul_div_cancel_left _ (by omega))
  have hcover : ∀ ord : StubOrder d m,
      (∃ r ≤ 2 * m, ε ≤ |(unpertActive v₀ ord r : ℝ) / n -
        (μ * (s r) ^ 2 - ∑' j : ℕ, (j : ℝ) * (p j).toReal * (s r) ^ j)|) →
      ∃ i ∈ range (K + 1), badA i ord ∨ badB i ord := fun ord ⟨r, hr, hbad⟩ ↦ by
    by_contra hall; push Not at hall
    linarith [uniform_grid_sandwich (by omega : 0 < K) hK_le_2m hVpos hmod v₀ ord
      (fun i hi ↦ ⟨lt_of_not_ge (hall i hi).1, lt_of_not_ge (hall i hi).2⟩) hr]
  have hbadA : ∀ i ∈ range (K + 1), ordProb (d := d) (m := m) (badA i) <
      δ / (2 * ((K : ℝ) + 1)) := fun i hi ↦ by
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hi); set g := i * (2 * m) / K
    have h3n : 3 / n < ε / 16 := (div_lt_iff₀ hVpos).mpr
      (by linarith [(div_lt_iff₀ hε).mp (hN₂.trans_le (Nat.cast_le.mpr hN2))])
    refine (ordProb_mono (Q := fun ord ↦ ε / 8 + 3 / n ≤ |(nRem (runExplore d v₀ ord g) : ℝ) / n -
        ((degreeSequenceSum d : ℝ) / n) * (s g) ^ 2|) fun ord h ↦ by
        dsimp only [badA] at h
        have hs1 : s g ≤ 1 :=
          (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.sub_le (2 * m) g)
        have hssq : (s g) ^ 2 ≤ 1 := by nlinarith [show 0 ≤ s g by dsimp only [s]; positivity]
        have hdiff : |((degreeSequenceSum d : ℝ) / n) * (s g) ^ 2 - μ * (s g) ^ 2| < ε / 16 := by
          rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (s g))]
          exact (mul_le_of_le_one_right (abs_nonneg _) hssq).trans_lt (hsum.trans_le hη_ε)
        linarith [abs_sub_le ((nRem (runExplore d v₀ ord g) : ℝ) / n)
          (((degreeSequenceSum d : ℝ) / n) * (s g) ^ 2) (μ * (s g) ^ 2)]).trans_lt
      ((ordProb_nRem_div_card_le hm hm1 v₀ (hgrid_le i hiK) (by linarith : 0 < ε / 8)).trans_lt ?_)
    have hN3' := (div_lt_iff₀ (by positivity : 0 < δ * (ε / 8) ^ 2)).mp
      (hN₃.trans_le (Nat.cast_le.mpr hN3))
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 16 * (m : ℝ) * (2 * ((K : ℝ) + 1)) ≤ 32 * μ * ((K : ℝ) + 1) * n := by
      nlinarith [show (0 : ℝ) < (K : ℝ) + 1 by positivity]
    nlinarith [sq_pos_of_pos hVpos]
  have hbadB : ∀ i ∈ range (K + 1), ordProb (d := d) (m := m) (badB i) <
      δ / (2 * ((K : ℝ) + 1)) := fun i hi ↦ by
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hi); set g := i * (2 * m) / K
    have hdet := happrox hNa hm hm1 (fun j hj ↦ (hdeg j hj).trans_le hη_a')
      (hsum.trans_le hη_a') g (hgrid_le i hiK)
    refine (ordProb_mono (Q := fun ord ↦ (ε / 8) * n ≤ |(unpertStubCount ord g : ℝ) -
        ∑ v : V, (d v : ℝ) * fallingProb (2 * m) g (d v)|) fun ord h ↦ by
        dsimp only [badB] at h
        have h1 : ε / 8 ≤ |(unpertStubCount ord g : ℝ) / n -
            (∑ v : V, (d v : ℝ) * fallingProb (2 * m) g (d v)) / n| := by
          linarith [abs_sub_le ((unpertStubCount ord g : ℝ) / n)
            ((∑ v : V, (d v : ℝ) * fallingProb (2 * m) g (d v)) / n)
            (∑' j : ℕ, (j : ℝ) * (p j).toReal * (s g) ^ j)]
        have h2 : (ε / 8) * n ≤ |((unpertStubCount ord g : ℝ) / n -
            (∑ v : V, (d v : ℝ) * fallingProb (2 * m) g (d v)) / n) * n| := by
          rw [abs_mul, abs_of_pos hVpos]; exact mul_le_mul_of_nonneg_right h1 hVpos.le
        rwa [sub_mul, div_mul_cancel₀ _ hVpos.ne', div_mul_cancel₀ _ hVpos.ne'] at h2).trans_lt
      ((ordProb_unpertStubCount_chebyshev hm g
        (mul_pos (by linarith : 0 < ε / 8) hVpos)).trans_lt ?_)
    refine (div_lt_div_of_pos_right (mul_lt_mul'' h2m_ub
      ((div_lt_iff₀ hVpos).mp (hmax.trans_le hη_1)) (by positivity) (Nat.cast_nonneg _))
      (sq_pos_of_pos (by positivity))).trans_eq ?_
    have hn_ne : n ≠ 0 := hVpos.ne'; have hε_ne : ε ≠ 0 := hε.ne'
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'; have hK1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [η₁]; field_simp; ring
  have hK1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
  refine (@ordProb_mono _ _ _ d m _ (fun ord ↦ ∃ i ∈ range (K + 1), badA i ord ∨ badB i ord) instP _
      hcover).trans_lt ((ordProb_biUnion_le (d := d) (m := m) (range (K + 1))
      (fun i ord ↦ badA i ord ∨ badB i ord)).trans_lt ?_)
  exact ((sum_le_sum fun i _ ↦ ordProb_union_le (badA i) (badB i)).trans_lt
    (sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (Nat.succ_ne_zero K)) fun i hi ↦
      add_lt_add (hbadA i hi) (hbadB i hi))).trans_eq (by
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]; field_simp; ring)

end UniformGrid

end PaperLib.ProbabilityTheory.ConfigurationModel
