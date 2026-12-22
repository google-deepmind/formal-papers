module

public import PaperLib.Computability.Complexity.BlumMeasure

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Recursive Measure Translation, Borodin's Gap Theorem, and Abstract Blum Hierarchy

Machine-independent recursive relatedness (`PaperLib.Computability.blumTranslationEnvelope`),
Borodin's Gap Theorem (`PaperLib.Computability.borodinGapBound`), McCreight–Meyer running-time
honesty (`PaperLib.Computability.IsHonestIn`, `PaperLib.Computability.honestyEnvelope`), and the
Abstract Blum Time Hierarchy Theorem (`PaperLib.Computability.hierarchyEnvelope`) over
`PaperLib.Computability.IsBlumMeasure`.

## Main declarations

- `PaperLib.Computability.blumTranslationEnvelope`,
  `PaperLib.Computability.exists_computable₂_blum_relatedness`:
  symmetric monotone computable translation envelope between any two Blum complexity measures.
- `PaperLib.Computability.borodinGapBound`,
  `PaperLib.Computability.exists_computable_borodin_gap`:
  Borodin's Gap Theorem via finite pigeonhole avoidance over `x + 2` disjoint stretch intervals.
- `PaperLib.Computability.IsHonestIn`, `PaperLib.Computability.honestyEnvelope`,
  `PaperLib.Computability.isHonestIn_codeCost`:
  `H`-honest bounds and intrinsic running-time honesty.
- `PaperLib.Computability.hierarchyEnvelope`,
  `PaperLib.Computability.predComplexityClass_ssubset_hierarchyEnvelope`,
  `PaperLib.Computability.complexityClass_ssubset_hierarchyEnvelope`,
  `PaperLib.Computability.predComplexityClass_ssubset_of_isHonestIn`,
  `PaperLib.Computability.complexityClass_ssubset_of_isHonestIn`: Abstract Blum Time Hierarchy
  Theorem and honest hierarchy corollary.
-/

public section

namespace PaperLib.Computability

open Encodable Denumerable Nat.Partrec

/-! ### Internal bounded-maximum and bounded-search combinators -/

section InternalCombinators

private def maxBelow (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => g 0
  | n + 1 => max (maxBelow g n) (g (n + 1))

private lemma le_maxBelow (g : ℕ → ℕ) {i n : ℕ} (hi : i ≤ n) : g i ≤ maxBelow g n := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    exact le_rfl
  | succ n ih =>
    rcases Nat.of_le_succ hi with hin | rfl
    · exact (ih hin).trans (le_max_left _ _)
    · exact le_max_right _ _

private lemma maxBelow_le_of_forall {g : ℕ → ℕ} {n B : ℕ} (h : ∀ i ≤ n, g i ≤ B) :
    maxBelow g n ≤ B := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    exact max_le (ih fun i hi ↦ h i (Nat.le_succ_of_le hi)) (h (n + 1) le_rfl)

private lemma computable_maxBelow {α : Type*} [Primcodable α] {b : α → ℕ} {g : α → ℕ → ℕ}
    (hb : Computable b) (hg : Computable₂ g) :
    Computable fun a : α ↦ maxBelow (g a) (b a) := by
  have hstep : Computable₂ fun (a : α) (q : ℕ × ℕ) ↦ max q.2 (g a (q.1 + 1)) :=
    (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine (Computable.nat_rec hb (hg.comp Computable.id (Computable.const 0)) hstep).of_eq fun a ↦ ?_
  dsimp only [id_eq]
  induction b a with
  | zero => rfl
  | succ n ih =>
    change max _ (g a (n + 1)) = max (maxBelow (g a) n) (g a (n + 1))
    rw [ih]

private def rectMax (ρ : ℕ → ℕ → ℕ → ℕ) (x y : ℕ) : ℕ :=
  maxBelow (fun i ↦ maxBelow (fun j ↦ maxBelow (fun e ↦ ρ e i j) i) y) x

private lemma le_rectMax (ρ : ℕ → ℕ → ℕ → ℕ) {e i j x y : ℕ}
    (he : e ≤ i) (hi : i ≤ x) (hj : j ≤ y) : ρ e i j ≤ rectMax ρ x y := by
  have h1 := le_maxBelow (fun e' ↦ ρ e' i j) he
  have h2 := le_maxBelow (fun j' ↦ maxBelow (fun e' ↦ ρ e' i j') i) hj
  have h3 := le_maxBelow (fun i' ↦ maxBelow (fun j' ↦ maxBelow (fun e' ↦ ρ e' i' j') i') y) hi
  exact h1.trans (h2.trans h3)

private lemma rectMax_mono (ρ : ℕ → ℕ → ℕ → ℕ) {x₁ x₂ y₁ y₂ : ℕ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : rectMax ρ x₁ y₁ ≤ rectMax ρ x₂ y₂ :=
  maxBelow_le_of_forall fun _ hi ↦ maxBelow_le_of_forall fun _ hj ↦
    maxBelow_le_of_forall fun _ he ↦ le_rectMax ρ he (hi.trans hx) (hj.trans hy)

private lemma computable₂_rectMax {ρ : ℕ → ℕ → ℕ → ℕ}
    (hρ : Computable fun p : (ℕ × ℕ) × ℕ ↦ ρ p.1.1 p.1.2 p.2) : Computable₂ (rectMax ρ) := by
  have hinner : Computable fun q : ℕ × ℕ ↦ maxBelow (fun e ↦ ρ e q.1 q.2) q.1 :=
    computable_maxBelow Computable.fst
      (hρ.comp ((Computable.snd.pair (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.fst))).to₂
  have hmid : Computable fun q : ℕ × ℕ ↦
      maxBelow (fun j ↦ maxBelow (fun e ↦ ρ e q.1 j) q.1) q.2 :=
    computable_maxBelow Computable.snd
      (hinner.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  exact (computable_maxBelow Computable.fst
    (hmid.comp (Computable.snd.pair (Computable.snd.comp Computable.fst))).to₂).to₂

private lemma computable_all_le {α : Type*} [Primcodable α]
    {b : α → ℕ} {p : α → ℕ → Bool} (hb : Computable b) (hp : Computable₂ p) :
    Computable fun a : α ↦ ((List.range (b a + 1)).find? fun i ↦ !p a i).isNone := by
  have hf := computable_find_range (Computable.succ.comp hb) (Primrec.not.to_comp.comp hp).to₂
  exact (Primrec.not.to_comp.comp (Primrec.option_isSome.to_comp.comp hf)).of_eq fun a ↦ by
    cases (List.range (b a + 1)).find? fun i ↦ !p a i <;> rfl

private lemma all_le_eq_true_iff {n : ℕ} {p : ℕ → Bool} :
    ((List.range (n + 1)).find? fun i ↦ !p i).isNone = true ↔ ∀ i ≤ n, p i = true := by
  rw [Option.isNone_iff_eq_none, List.find?_eq_none]
  simp only [List.mem_range, Nat.lt_succ_iff, Bool.not_eq_true', Bool.not_eq_false]

end InternalCombinators

/-! ### Blum's Recursive Relatedness Theorem -/

section RecursiveRelatedness

private noncomputable def localTrans (Φ Ψ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] [IsBlumMeasure Ψ]
    (e x y : ℕ) : ℕ :=
  max (costIfExact Φ Ψ id (fun _ _ h ↦ h) ((ofNat Code e, x), y))
    (costIfExact Ψ Φ id (fun _ _ h ↦ h) ((ofNat Code e, x), y))

private lemma computable_localTrans (Φ Ψ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] [IsBlumMeasure Ψ] :
    Computable fun p : (ℕ × ℕ) × ℕ ↦ localTrans Φ Ψ p.1.1 p.1.2 p.2 := by
  have hargs : Computable fun p : (ℕ × ℕ) × ℕ ↦ ((ofNat Code p.1.1, p.1.2), p.2) :=
    (((Computable.ofNat Code).comp (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)).pair Computable.snd
  exact Primrec.nat_max.to_comp.comp
    ((computable_costIfExact Φ Ψ Computable.id fun _ _ h ↦ h).comp hargs)
    ((computable_costIfExact Ψ Φ Computable.id fun _ _ h ↦ h).comp hargs)

/-- Monotone two-argument recursive translation envelope `blumTranslationEnvelope Φ Ψ x y` between
two Blum complexity measures `Φ` and `Ψ`, taking the maximum over `0 ≤ i ≤ x`, `0 ≤ j ≤ y`,
`0 ≤ e ≤ i` of the exact-cost cross-translations in both directions. -/
noncomputable def blumTranslationEnvelope (Φ Ψ : Code → ℕ →. ℕ)
    [IsBlumMeasure Φ] [IsBlumMeasure Ψ] (x y : ℕ) : ℕ :=
  rectMax (localTrans Φ Ψ) x y

/-- `blumTranslationEnvelope Φ Ψ` is a total computable two-argument function. -/
theorem computable₂_blumTranslationEnvelope (Φ Ψ : Code → ℕ →. ℕ)
    [IsBlumMeasure Φ] [IsBlumMeasure Ψ] :
    Computable₂ (blumTranslationEnvelope Φ Ψ) :=
  computable₂_rectMax (computable_localTrans Φ Ψ)

section RelatednessLemmas

variable {Φ Ψ : Code → ℕ →. ℕ} [IsBlumMeasure Φ] [IsBlumMeasure Ψ]

/-- `blumTranslationEnvelope Φ Ψ` is monotone in both arguments. -/
@[gcongr]
theorem blumTranslationEnvelope_mono {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    blumTranslationEnvelope Φ Ψ x₁ y₁ ≤ blumTranslationEnvelope Φ Ψ x₂ y₂ :=
  rectMax_mono (localTrans Φ Ψ) hx hy

/-- Forward domination: for every code `c` and input `x ≥ encode c`, if `u ∈ Φ c x` and
`v ∈ Ψ c x`, then `v ≤ blumTranslationEnvelope Φ Ψ x u`. -/
theorem le_blumTranslationEnvelope_of_mem {c : Code} {x u v : ℕ} (hx : encode c ≤ x)
    (hu : u ∈ Φ c x) (hv : v ∈ Ψ c x) :
    v ≤ blumTranslationEnvelope Φ Ψ x u := by
  have hloc : v ≤ localTrans Φ Ψ (encode c) x u := by
    dsimp only [localTrans]
    rw [ofNat_encode, costIfExact_eq_of_mem hu hv]
    exact le_max_left _ _
  exact hloc.trans (le_rectMax (localTrans Φ Ψ) hx le_rfl le_rfl)

/-- Symmetric reverse domination: for every code `c` and input `x ≥ encode c`, if `u ∈ Φ c x` and
`v ∈ Ψ c x`, then `u ≤ blumTranslationEnvelope Φ Ψ x v`. -/
theorem le_blumTranslationEnvelope_symm_of_mem {c : Code} {x u v : ℕ} (hx : encode c ≤ x)
    (hu : u ∈ Φ c x) (hv : v ∈ Ψ c x) :
    u ≤ blumTranslationEnvelope Φ Ψ x v := by
  have hloc : u ≤ localTrans Φ Ψ (encode c) x v := by
    dsimp only [localTrans]
    rw [ofNat_encode, costIfExact_eq_of_mem hv hu]
    exact le_max_right _ _
  exact hloc.trans (le_rectMax (localTrans Φ Ψ) hx le_rfl le_rfl)

/-- Eventual two-sided domination on `dom(c.eval)` for any code `c`. -/
theorem exists_eventually_le_blumTranslationEnvelope (c : Code) :
    ∃ N, ∀ x ≥ N, (c.eval x).Dom →
      ∃ u ∈ Φ c x, ∃ v ∈ Ψ c x,
        v ≤ blumTranslationEnvelope Φ Ψ x u ∧ u ≤ blumTranslationEnvelope Φ Ψ x v := by
  refine ⟨encode c, fun x hx hdom ↦ ?_⟩
  obtain ⟨u, hu⟩ := (IsBlumMeasure.mem_dom_iff Φ).2 hdom
  obtain ⟨v, hv⟩ := (IsBlumMeasure.mem_dom_iff Ψ).2 hdom
  exact ⟨u, hu, v, hv,
    le_blumTranslationEnvelope_of_mem hx hu hv,
    le_blumTranslationEnvelope_symm_of_mem hx hu hv⟩

/-- Complexity-class translation `Comp_Φ(t) ⊆ Comp_Ψ(x ↦ blumTranslationEnvelope Φ Ψ x (t x))`. -/
theorem complexityClass_subset_blumTranslationEnvelope (t : ℕ → ℕ) :
    complexityClass Φ t ⊆ complexityClass Ψ (fun x ↦ blumTranslationEnvelope Φ Ψ x (t x)) := by
  intro f hf
  obtain ⟨c, hcf, hrun⟩ := mem_complexityClass_iff.1 hf
  obtain ⟨hdom, M, hM⟩ := runsWithinAE_iff.1 hrun
  refine mem_complexityClass_iff.2 ⟨c, hcf, runsWithinAE_iff.2 ⟨hdom, max M (encode c), ?_⟩⟩
  intro x hx
  obtain ⟨u, hut, hu⟩ := hM x ((le_max_left M (encode c)).trans hx)
  obtain ⟨v, hv⟩ := (IsBlumMeasure.mem_dom_iff Ψ).2 (hdom x)
  exact ⟨v, (le_blumTranslationEnvelope_of_mem ((le_max_right M (encode c)).trans hx) hu hv).trans
    (blumTranslationEnvelope_mono le_rfl hut), hv⟩

/-- Symmetric complexity-class translation
`Comp_Ψ(t) ⊆ Comp_Φ(x ↦ blumTranslationEnvelope Φ Ψ x (t x))`. -/
theorem complexityClass_subset_blumTranslationEnvelope_symm (t : ℕ → ℕ) :
    complexityClass Ψ t ⊆ complexityClass Φ (fun x ↦ blumTranslationEnvelope Φ Ψ x (t x)) := by
  intro f hf
  obtain ⟨c, hcf, hrun⟩ := mem_complexityClass_iff.1 hf
  obtain ⟨hdom, M, hM⟩ := runsWithinAE_iff.1 hrun
  refine mem_complexityClass_iff.2 ⟨c, hcf, runsWithinAE_iff.2 ⟨hdom, max M (encode c), ?_⟩⟩
  intro x hx
  obtain ⟨v, hvt, hv⟩ := hM x ((le_max_left M (encode c)).trans hx)
  obtain ⟨u, hu⟩ := (IsBlumMeasure.mem_dom_iff Φ).2 (hdom x)
  exact ⟨u,
    (le_blumTranslationEnvelope_symm_of_mem ((le_max_right M (encode c)).trans hx) hu hv).trans
      (blumTranslationEnvelope_mono le_rfl hvt), hu⟩

/-- Predicate complexity-class translation from `Φ` to `Ψ`. -/
theorem predComplexityClass_subset_blumTranslationEnvelope (t : ℕ → ℕ) :
    predComplexityClass Φ t ⊆
      predComplexityClass Ψ (fun x ↦ blumTranslationEnvelope Φ Ψ x (t x)) := fun _ hP ↦
  mem_predComplexityClass_iff.2
    (complexityClass_subset_blumTranslationEnvelope t (mem_predComplexityClass_iff.1 hP))

/-- Symmetric predicate complexity-class translation from `Ψ` to `Φ`. -/
theorem predComplexityClass_subset_blumTranslationEnvelope_symm (t : ℕ → ℕ) :
    predComplexityClass Ψ t ⊆
      predComplexityClass Φ (fun x ↦ blumTranslationEnvelope Φ Ψ x (t x)) := fun _ hP ↦
  mem_predComplexityClass_iff.2
    (complexityClass_subset_blumTranslationEnvelope_symm t (mem_predComplexityClass_iff.1 hP))

end RelatednessLemmas

/-- **Blum's Recursive Relatedness Theorem**: for any two Blum complexity measures `Φ` and `Ψ`,
there exists a monotone total computable function `R : ℕ → ℕ → ℕ` bounding each measure in terms of
the other almost everywhere on halting inputs and sandwiching `complexityClass` in both
directions. -/
theorem exists_computable₂_blum_relatedness (Φ Ψ : Code → ℕ →. ℕ)
    [IsBlumMeasure Φ] [IsBlumMeasure Ψ] :
    ∃ R : ℕ → ℕ → ℕ, Computable₂ R ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → R x₁ y₁ ≤ R x₂ y₂) ∧
      (∀ c : Code, ∃ N, ∀ x ≥ N, (c.eval x).Dom →
        ∃ u ∈ Φ c x, ∃ v ∈ Ψ c x, v ≤ R x u ∧ u ≤ R x v) ∧
      (∀ t : ℕ → ℕ, complexityClass Φ t ⊆ complexityClass Ψ (fun x ↦ R x (t x)) ∧
        complexityClass Ψ t ⊆ complexityClass Φ (fun x ↦ R x (t x))) :=
  ⟨blumTranslationEnvelope Φ Ψ, computable₂_blumTranslationEnvelope Φ Ψ,
    fun _ _ _ _ hx hy ↦ blumTranslationEnvelope_mono hx hy,
    exists_eventually_le_blumTranslationEnvelope,
    fun t ↦ ⟨complexityClass_subset_blumTranslationEnvelope t,
      complexityClass_subset_blumTranslationEnvelope_symm t⟩⟩

end RecursiveRelatedness

/-! ### Borodin's Gap Theorem -/

section BorodinGap

private def gapCand (r b : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => b x
  | k + 1 => r (gapCand r b x k) + 1

private lemma computable₂_gapCand {r b : ℕ → ℕ} (hr : Computable r) (hb : Computable b) :
    Computable₂ (gapCand r b) := by
  have hstep : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) ↦ r q.2 + 1 :=
    (Computable.succ.comp (hr.comp (Computable.snd.comp Computable.snd))).to₂
  refine Computable₂.mk <|
    (Computable.nat_rec Computable.snd (hb.comp Computable.fst) hstep).of_eq fun ⟨x, k⟩ ↦ ?_
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih =>
    change r _ + 1 = r (gapCand r b x k) + 1
    rw [ih]

private lemma le_gapCand_of_le_self {r b : ℕ → ℕ} (hr : ∀ y, y ≤ r y) (x k : ℕ) :
    b x ≤ gapCand r b x k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans ((hr (gapCand r b x k)).trans (Nat.le_succ _))

private lemma gapCand_strictMono {r b : ℕ → ℕ} (hr : ∀ y, y ≤ r y) (x : ℕ) :
    StrictMono (gapCand r b x) :=
  strictMono_nat_of_lt_succ fun k ↦ Nat.lt_succ_of_le (hr (gapCand r b x k))

private lemma gapCand_disjoint {r b : ℕ → ℕ} (hr : ∀ y, y ≤ r y) {x j k z : ℕ}
    (hjk : j < k)
    (hj : gapCand r b x j < z ∧ z ≤ r (gapCand r b x j))
    (hk : gapCand r b x k < z ∧ z ≤ r (gapCand r b x k)) : False := by
  have hstep : r (gapCand r b x j) + 1 ≤ gapCand r b x k := by
    change gapCand r b x (j + 1) ≤ gapCand r b x k
    exact (gapCand_strictMono hr x).monotone (Nat.succ_le_of_lt hjk)
  omega

private noncomputable def gapEntryClear (Φ : Code → ℕ →. ℕ) (r : ℕ → ℕ) (x u e : ℕ) : Bool :=
  match costWithin Φ ((ofNat Code e, x), r u) with
  | Option.none => true
  | Option.some z => decide (z ≤ u)

private lemma gapEntryClear_eq_true_iff {Φ : Code → ℕ →. ℕ} {r : ℕ → ℕ} {x u e : ℕ} :
    gapEntryClear Φ r x u e = true ↔
      ∀ z ∈ Φ (ofNat Code e) x, ¬ (u < z ∧ z ≤ r u) := by
  dsimp only [gapEntryClear]
  cases hc : costWithin Φ ((ofNat Code e, x), r u) with
  | none =>
    simp only [true_iff]
    intro z hz ⟨_, hzru⟩
    exact costWithin_eq_none_iff.1 hc z hzru hz
  | some z₀ =>
    obtain ⟨hz₀_le, hz₀_mem⟩ := costWithin_eq_some_iff.1 hc
    simp only [decide_eq_true_eq]
    refine ⟨fun hz₀u z hz ⟨huz, _⟩ ↦ ?_, fun hall ↦ ?_⟩
    · obtain rfl : z = z₀ := Part.mem_unique hz hz₀_mem
      exact huz.not_ge hz₀u
    · exact le_of_not_gt fun huz₀ ↦ hall z₀ hz₀_mem ⟨huz₀, hz₀_le⟩

private noncomputable def gapLevelClear (Φ : Code → ℕ →. ℕ) (r b : ℕ → ℕ) (x k : ℕ) : Bool :=
  ((List.range (x + 1)).find? fun e ↦ !gapEntryClear Φ r x (gapCand r b x k) e).isNone

private lemma gapLevelClear_eq_true_iff {Φ : Code → ℕ →. ℕ} {r b : ℕ → ℕ} {x k : ℕ} :
    gapLevelClear Φ r b x k = true ↔
      ∀ e ≤ x, ∀ z ∈ Φ (ofNat Code e) x,
        ¬ (gapCand r b x k < z ∧ z ≤ r (gapCand r b x k)) := by
  simp only [gapLevelClear, all_le_eq_true_iff, gapEntryClear_eq_true_iff]

private lemma exists_gapLevelClear {Φ : Code → ℕ →. ℕ} {r b : ℕ → ℕ}
    (hr : ∀ y, y ≤ r y) (x : ℕ) :
    ∃ k ≤ x + 1, gapLevelClear Φ r b x k = true := by
  by_contra h
  push Not at h
  have hbad : ∀ k : Fin (x + 2), ∃ e : Fin (x + 1),
      ∃ z ∈ Φ (ofNat Code e.val) x,
        gapCand r b x k.val < z ∧ z ≤ r (gapCand r b x k.val) := by
    intro ⟨k, hk⟩
    have hnot : ¬ gapLevelClear Φ r b x k = true := by
      rw [Bool.not_eq_true]
      exact Bool.eq_false_iff.2 (h k (Nat.lt_succ_iff.1 hk))
    rw [gapLevelClear_eq_true_iff] at hnot
    push Not at hnot
    obtain ⟨e, hex, z, hz, hzk⟩ := hnot
    exact ⟨⟨e, Nat.lt_succ_of_le hex⟩, z, hz, hzk⟩
  choose f hf using hbad
  have hcard : Fintype.card (Fin (x + 1)) < Fintype.card (Fin (x + 2)) := by simp
  obtain ⟨k₁, k₂, hk_ne, hfk⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  obtain ⟨z₁, hz₁, hk₁⟩ := hf k₁
  obtain ⟨z₂, hz₂, hk₂⟩ := hf k₂
  rw [hfk] at hz₁
  obtain rfl : z₁ = z₂ := Part.mem_unique hz₁ hz₂
  rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
  · exact gapCand_disjoint hr hlt hk₁ hk₂
  · exact hk_ne (Fin.ext heq)
  · exact gapCand_disjoint hr hgt hk₂ hk₁

private lemma computable₂_gapLevelClear (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {r b : ℕ → ℕ} (hr : Computable r) (hb : Computable b) :
    Computable₂ (gapLevelClear Φ r b) := by
  have hcand : Computable fun q : (ℕ × ℕ) × ℕ ↦ gapCand r b q.1.1 q.1.2 :=
    (computable₂_gapCand hr hb).comp
      (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)
  have hcw : Computable fun q : (ℕ × ℕ) × ℕ ↦
      costWithin Φ ((ofNat Code q.2, q.1.1), r (gapCand r b q.1.1 q.1.2)) :=
    (computable_costWithin Φ).comp
      ((((Computable.ofNat Code).comp Computable.snd).pair
        (Computable.fst.comp Computable.fst)).pair (hr.comp hcand))
  have hle : Computable₂ fun (q : (ℕ × ℕ) × ℕ) (z : ℕ) ↦
      decide (z ≤ gapCand r b q.1.1 q.1.2) :=
    (Primrec.nat_le.computablePred.decide.comp
      (Computable.snd.pair (hcand.comp Computable.fst))).to₂
  have hentry : Computable₂ fun (p : ℕ × ℕ) (e : ℕ) ↦
      gapEntryClear Φ r p.1 (gapCand r b p.1 p.2) e := by
    refine Computable₂.mk <| (Computable.option_casesOn hcw (Computable.const true) hle).of_eq
      fun ⟨p, e⟩ ↦ ?_
    dsimp only [gapEntryClear]
    cases costWithin Φ ((ofNat Code e, p.1), r (gapCand r b p.1 p.2)) <;> rfl
  exact (computable_all_le Computable.fst hentry).to₂

/-- Explicit gap bound `borodinGapBound Φ r b x` for Borodin's Gap Theorem: evaluates `x + 2`
iterated thresholds `u_0(x) = b x`, `u_{k+1}(x) = r (u_k(x)) + 1`, finds the least `k ≤ x + 1`
whose interval `(u_k(x), r(u_k(x))]` contains no cost `Φ (ofNat Code e) x` for `e ≤ x`, and outputs
`u_k(x)`. -/
noncomputable def borodinGapBound (Φ : Code → ℕ →. ℕ) (r b : ℕ → ℕ) (x : ℕ) : ℕ :=
  gapCand r b x (((List.range (x + 2)).find? (gapLevelClear Φ r b x)).getD 0)

/-- For any Blum complexity measure `Φ` and computable `r, b : ℕ → ℕ`, `borodinGapBound Φ r b` is
a total computable function. -/
theorem computable_borodinGapBound (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {r b : ℕ → ℕ} (hr : Computable r) (hb : Computable b) :
    Computable (borodinGapBound Φ r b) := by
  have hk : Computable fun x : ℕ ↦
      ((List.range (x + 2)).find? (gapLevelClear Φ r b x)).getD 0 :=
    Computable.option_getD
      (computable_find_range (Computable.succ.comp Computable.succ)
        (computable₂_gapLevelClear Φ hr hb))
      (Computable.const 0)
  exact (computable₂_gapCand hr hb).comp Computable.id hk

/-- If `y ≤ r y` everywhere, then `b x ≤ borodinGapBound Φ r b x` for every `x : ℕ`. -/
theorem le_borodinGapBound (Φ : Code → ℕ →. ℕ) {r b : ℕ → ℕ} (hr : ∀ y, y ≤ r y) (x : ℕ) :
    b x ≤ borodinGapBound Φ r b x :=
  le_gapCand_of_le_self hr x _

/-- Gap-avoidance property of `borodinGapBound`: whenever `y ≤ r y` for all `y`, for every code
`c` and every input `x ≥ encode c`, no cost `z ∈ Φ c x` satisfies
`borodinGapBound Φ r b x < z ≤ r (borodinGapBound Φ r b x)`. -/
theorem le_borodinGapBound_of_mem_of_le_comp {Φ : Code → ℕ →. ℕ} {r b : ℕ → ℕ}
    (hr : ∀ y, y ≤ r y) {c : Code} {x z : ℕ} (hx : encode c ≤ x)
    (hz : z ∈ Φ c x) (hzr : z ≤ r (borodinGapBound Φ r b x)) :
    z ≤ borodinGapBound Φ r b x := by
  obtain ⟨k₀, hk₀_le, hk₀_clear⟩ := exists_gapLevelClear (Φ := Φ) (b := b) hr x
  cases hfind : (List.range (x + 2)).find? (gapLevelClear Φ r b x) with
  | none =>
    have hall := List.find?_eq_none.1 hfind k₀ (List.mem_range.2 (Nat.lt_succ_of_le hk₀_le))
    exact (hall hk₀_clear).elim
  | some k =>
    have hk_clear : gapLevelClear Φ r b x k = true := List.find?_some hfind
    have heq : borodinGapBound Φ r b x = gapCand r b x k := by
      simp [borodinGapBound, hfind]
    rw [heq] at hzr ⊢
    by_contra hgt
    have hlt : gapCand r b x k < z := lt_of_not_ge hgt
    have hzc : z ∈ Φ (ofNat Code (encode c)) x := by rwa [ofNat_encode]
    exact gapLevelClear_eq_true_iff.1 hk_clear (encode c) hx z hzc ⟨hlt, hzr⟩

/-- Exact complexity-class equality in Borodin's Gap Theorem:
`complexityClass Φ (borodinGapBound Φ r b) = complexityClass Φ (r ∘ borodinGapBound Φ r b)`. -/
theorem complexityClass_borodinGapBound_eq (Φ : Code → ℕ →. ℕ) {r b : ℕ → ℕ}
    (hr : ∀ y, y ≤ r y) :
    complexityClass Φ (borodinGapBound Φ r b) =
      complexityClass Φ (r ∘ borodinGapBound Φ r b) := by
  refine Set.Subset.antisymm
    (complexityClass_mono fun x ↦ hr (borodinGapBound Φ r b x)) ?_
  intro f hf
  obtain ⟨c, hcf, hrun⟩ := mem_complexityClass_iff.1 hf
  obtain ⟨hdom, N, hN⟩ := runsWithinAE_iff.1 hrun
  refine mem_complexityClass_iff.2 ⟨c, hcf, runsWithinAE_iff.2 ⟨hdom, max N (encode c), ?_⟩⟩
  intro x hx
  obtain ⟨z, hzr, hz⟩ := hN x ((le_max_left N (encode c)).trans hx)
  exact ⟨z, le_borodinGapBound_of_mem_of_le_comp hr ((le_max_right N (encode c)).trans hx) hz hzr,
    hz⟩

/-- Exact $0$-$1$ predicate complexity-class equality in Borodin's Gap Theorem:
`predComplexityClass Φ (borodinGapBound Φ r b) = predComplexityClass Φ (r ∘ borodinGapBound Φ r b)`.
-/
theorem predComplexityClass_borodinGapBound_eq (Φ : Code → ℕ →. ℕ) {r b : ℕ → ℕ}
    (hr : ∀ y, y ≤ r y) :
    predComplexityClass Φ (borodinGapBound Φ r b) =
      predComplexityClass Φ (r ∘ borodinGapBound Φ r b) := by
  ext P
  simp only [mem_predComplexityClass_iff, complexityClass_borodinGapBound_eq Φ hr]

/-- **Borodin's Gap Theorem** (existential statement): for any Blum complexity measure `Φ`, any
computable stretch operator `r : ℕ → ℕ` with `∀ y, y ≤ r y`, and any computable lower envelope
`b : ℕ → ℕ`, there exists a computable bound `t : ℕ → ℕ` dominating `b` everywhere whose gap
`(t x, r (t x)]` is avoided by every code `c` for `x ≥ encode c`, so that
`complexityClass Φ t = complexityClass Φ (r ∘ t)` and
`predComplexityClass Φ t = predComplexityClass Φ (r ∘ t)`. -/
theorem exists_computable_borodin_gap (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {r b : ℕ → ℕ} (hr_comp : Computable r) (hr_le : ∀ y, y ≤ r y) (hb_comp : Computable b) :
    ∃ t : ℕ → ℕ, Computable t ∧ (∀ x, b x ≤ t x) ∧
      (∀ c : Code, ∀ x ≥ encode c, ∀ z ∈ Φ c x, z ≤ r (t x) → z ≤ t x) ∧
      complexityClass Φ t = complexityClass Φ (r ∘ t) ∧
      predComplexityClass Φ t = predComplexityClass Φ (r ∘ t) :=
  ⟨borodinGapBound Φ r b, computable_borodinGapBound Φ hr_comp hb_comp,
    le_borodinGapBound Φ hr_le,
    fun _ _ hx _ hz hzr ↦ le_borodinGapBound_of_mem_of_le_comp hr_le hx hz hzr,
    complexityClass_borodinGapBound_eq Φ hr_le, predComplexityClass_borodinGapBound_eq Φ hr_le⟩

end BorodinGap

/-! ### Honest bounds, McCreight–Meyer running-time honesty, and Abstract Blum Hierarchy -/

/-- A total bound `t : ℕ → ℕ` is **`H`-honest** in `Φ` (for `H : ℕ → ℕ → ℕ`) if there exists a code
`c : Code` computing `t` everywhere whose cost `Φ c x` is bounded by `H x (t x)` for all
sufficiently large `x`. -/
def IsHonestIn (Φ : Code → ℕ →. ℕ) (H : ℕ → ℕ → ℕ) (t : ℕ → ℕ) : Prop :=
  ∃ c : Code, (∀ x, t x ∈ c.eval x) ∧ ∃ N, ∀ x ≥ N, ∃ k ≤ H x (t x), k ∈ Φ c x

/-- Equivalence characterization of `PaperLib.Computability.IsHonestIn`. -/
theorem isHonestIn_iff {Φ : Code → ℕ →. ℕ} {H : ℕ → ℕ → ℕ} {t : ℕ → ℕ} :
    IsHonestIn Φ H t ↔ ∃ c, (∀ x, t x ∈ c.eval x) ∧ ∃ N, ∀ x ≥ N, ∃ k ≤ H x (t x), k ∈ Φ c x :=
  Iff.rfl

/-- Bridge between `IsHonestIn` and `complexityClass`: every `H`-honest bound `t` belongs to
`complexityClass Φ (fun x ↦ H x (t x))`. -/
theorem IsHonestIn.mem_complexityClass {Φ : Code → ℕ →. ℕ} {H : ℕ → ℕ → ℕ} {t : ℕ → ℕ}
    (ht : IsHonestIn Φ H t) : t ∈ complexityClass Φ (fun x ↦ H x (t x)) := by
  obtain ⟨c, hct, N, hN⟩ := ht
  exact mem_complexityClass_iff.2
    ⟨c, hct, runsWithinAE_iff.2 ⟨fun x ↦ Part.dom_iff_mem.2 ⟨t x, hct x⟩, N, hN⟩⟩

/-- Every `H`-honest bound in `Φ` is a total computable function. -/
theorem IsHonestIn.computable {Φ : Code → ℕ →. ℕ} {H : ℕ → ℕ → ℕ} {t : ℕ → ℕ}
    (ht : IsHonestIn Φ H t) : Computable t :=
  computable_of_mem_complexityClass ht.mem_complexityClass

/-- Enlarging the envelope `H₁ ≤ H₂` preserves `H`-honesty. -/
theorem IsHonestIn.mono {Φ : Code → ℕ →. ℕ} {H₁ H₂ : ℕ → ℕ → ℕ} {t : ℕ → ℕ}
    (ht : IsHonestIn Φ H₁ t) (hH : ∀ x y, H₁ x y ≤ H₂ x y) : IsHonestIn Φ H₂ t := by
  obtain ⟨c, hct, N, hN⟩ := ht
  refine ⟨c, hct, N, fun x hx ↦ ?_⟩
  obtain ⟨k, hk, hmem⟩ := hN x hx
  exact ⟨k, hk.trans (hH x (t x)), hmem⟩

/-- Non-vacuity witness for `IsHonestIn` on `stepBlumMeasure`: `(fun _ ↦ 0)` is `(fun x _ ↦ x + 1)`-
honest under `stepBlumMeasure`. -/
theorem exists_isHonestIn :
    ∃ t : ℕ → ℕ, IsHonestIn stepBlumMeasure (fun x _ ↦ x + 1) t :=
  ⟨fun _ ↦ 0, Code.const 0, fun x ↦ by simp,
    0, fun x _ ↦ ⟨x + 1, le_rfl, by
      change x + 1 ∈ stepBlumMeasure Code.zero x
      simp⟩⟩

/-- Non-tautology witness for `IsHonestIn`: for every `Φ` and `H`, there exists `t : ℕ → ℕ` that is
not `H`-honest in `Φ`. -/
theorem exists_not_isHonestIn (Φ : Code → ℕ →. ℕ) (H : ℕ → ℕ → ℕ) :
    ∃ t : ℕ → ℕ, ¬ IsHonestIn Φ H t :=
  ⟨predChar {e : ℕ | ((ofNat Code e).eval e).Dom}, fun ht ↦
    (notMem_predComplexityClass_halting Φ
      (fun x ↦ H x (predChar {e : ℕ | ((ofNat Code e).eval e).Dom} x))).2
      ht.mem_complexityClass⟩

section HonestyTheorem

private noncomputable def costGraphCode (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] : Code :=
  (Code.exists_code.1 <|
    Partrec₂.unpaired'.2 <|
      ((IsBlumMeasure.partrec₂ Φ).comp
        ((Computable.ofNat Code).comp Computable.fst) Computable.snd).to₂).choose

private lemma eval_curry_costGraphCode (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] (c : Code) (x : ℕ) :
    (Code.curry (costGraphCode Φ) (encode c)).eval x = Φ c x := by
  have hspec := congrFun (Code.exists_code.1 <|
    Partrec₂.unpaired'.2 <|
      ((IsBlumMeasure.partrec₂ Φ).comp
        ((Computable.ofNat Code).comp Computable.fst) Computable.snd).to₂).choose_spec
    (Nat.pair (encode c) x)
  rw [Code.eval_curry]
  exact hspec.trans (by simp [Nat.unpaired])

private noncomputable def costProg (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] (c : Code) : Code :=
  Code.curry (costGraphCode Φ) (encode c)

private lemma computable_costProg (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] :
    Computable (costProg Φ) :=
  (Code.primrec₂_curry.comp (Primrec.const (costGraphCode Φ)) Primrec.encode).to_comp

private lemma dom_eval_costProg (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] (c : Code) (x : ℕ)
    (hc : (c.eval x).Dom) : ((costProg Φ c).eval x).Dom := by
  rw [costProg, eval_curry_costGraphCode]
  exact (IsBlumMeasure.dom_iff (Φ := Φ) c x).2 hc

private noncomputable def localHonesty (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] (e x y : ℕ) : ℕ :=
  costIfExact Φ Φ (costProg Φ) (dom_eval_costProg Φ) ((ofNat Code e, x), y)

/-- Fixed McCreight–Meyer running-time honesty envelope `honestyEnvelope Φ : ℕ → ℕ → ℕ`: bounds the
`Φ`-cost of the curried cost-evaluator `d_e` whenever `Φ (ofNat Code e) i = j` over `0 ≤ i ≤ x`,
`0 ≤ j ≤ y`, `0 ≤ e ≤ i`. -/
noncomputable def honestyEnvelope (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] (x y : ℕ) : ℕ :=
  rectMax (localHonesty Φ) x y

/-- `honestyEnvelope Φ` is a total computable two-argument function. -/
theorem computable₂_honestyEnvelope (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] :
    Computable₂ (honestyEnvelope Φ) := by
  refine computable₂_rectMax ?_
  have hargs : Computable fun p : (ℕ × ℕ) × ℕ ↦ ((ofNat Code p.1.1, p.1.2), p.2) :=
    (((Computable.ofNat Code).comp (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)).pair Computable.snd
  exact (computable_costIfExact Φ Φ (computable_costProg Φ) (dom_eval_costProg Φ)).comp hargs

/-- `honestyEnvelope Φ` is monotone in both arguments. -/
@[gcongr]
theorem honestyEnvelope_mono {Φ : Code → ℕ →. ℕ} [IsBlumMeasure Φ]
    {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    honestyEnvelope Φ x₁ y₁ ≤ honestyEnvelope Φ x₂ y₂ :=
  rectMax_mono (localHonesty Φ) hx hy

/-- **Intrinsic honesty of every total code's running time**: for every Blum measure `Φ` and every
total code `c`, the exact cost function `codeCost Φ c hc` is `(honestyEnvelope Φ)`-honest in `Φ`. -/
theorem isHonestIn_codeCost (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] (c : Code)
    (hc : ∀ x, (c.eval x).Dom) :
    IsHonestIn Φ (honestyEnvelope Φ) (codeCost Φ c hc) := by
  refine ⟨costProg Φ c, fun x ↦ ?_, encode c, fun x hx ↦ ?_⟩
  · rw [costProg, eval_curry_costGraphCode]
    exact codeCost_mem Φ c hc x
  · obtain ⟨m, hm⟩ := (IsBlumMeasure.mem_dom_iff Φ).2 (dom_eval_costProg Φ c x (hc x))
    have hm_eq : localHonesty Φ (encode c) x (codeCost Φ c hc x) = m := by
      dsimp only [localHonesty]
      rw [ofNat_encode]
      exact costIfExact_eq_of_mem (codeCost_mem Φ c hc x) hm
    exact ⟨m, hm_eq ▸ le_rectMax (localHonesty Φ) hx le_rfl le_rfl, hm⟩

/-- Existential summary of McCreight–Meyer intrinsic running-time honesty: every Blum complexity
measure `Φ` admits a monotone total computable envelope `H : ℕ → ℕ → ℕ` making every total code's
exact running time `H`-honest in `Φ`. -/
theorem exists_computable₂_honestyEnvelope (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] :
    ∃ H : ℕ → ℕ → ℕ,
      Computable₂ H ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → H x₁ y₁ ≤ H x₂ y₂) ∧
      ∀ (c : Code) (hc : ∀ x, (c.eval x).Dom), IsHonestIn Φ H (codeCost Φ c hc) :=
  ⟨honestyEnvelope Φ, computable₂_honestyEnvelope Φ,
    fun _ _ _ _ hx hy ↦ honestyEnvelope_mono hx hy, isHonestIn_codeCost Φ⟩

end HonestyTheorem

section AbstractHierarchy

private noncomputable def hierDiag (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] (b x : ℕ) : ℕ :=
  match evalWithinCost Φ ((ofNat Code x.unpair.1, x), b) with
  | Option.some 0 => 1
  | _ => 0

private lemma hierDiag_eq_zero_or_one (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] (b x : ℕ) :
    hierDiag Φ b x = 0 ∨ hierDiag Φ b x = 1 := by
  dsimp only [hierDiag]
  cases evalWithinCost Φ ((ofNat Code x.unpair.1, x), b) with
  | none => exact Or.inl rfl
  | some v => cases v <;> [exact Or.inr rfl; exact Or.inl rfl]

private lemma computable₂_hierDiag (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] :
    Computable₂ (hierDiag Φ) := by
  have hev : Computable fun q : ℕ × ℕ ↦
      evalWithinCost Φ ((ofNat Code q.2.unpair.1, q.2), q.1) :=
    (computable_evalWithinCost Φ).comp
      ((((Computable.ofNat Code).comp
        (Primrec.fst.to_comp.comp (Computable.unpair.comp Computable.snd))).pair
        Computable.snd).pair Computable.fst)
  have hbranch : Computable₂ fun (_ : ℕ × ℕ) (v : ℕ) ↦ cond (decide (v = 0)) 1 0 :=
    (Computable.cond
      (Primrec.eq.computablePred.decide.comp (Computable.snd.pair (Computable.const 0)))
      (Computable.const 1) (Computable.const 0)).to₂
  refine Computable₂.mk <| (Computable.option_casesOn hev (Computable.const 0) hbranch).of_eq
    fun q ↦ ?_
  dsimp only [hierDiag]
  cases evalWithinCost Φ ((ofNat Code q.2.unpair.1, q.2), q.1) with
  | none => rfl
  | some v => cases v <;> rfl

private noncomputable def hierDiagCode (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] : Code :=
  (Code.exists_code.1 <|
    Partrec.nat_iff.1 (Partrec₂.unpaired.2 (computable₂_hierDiag Φ).partrec₂)).choose

private lemma eval_hierDiagCode (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] (b x : ℕ) :
    (hierDiagCode Φ).eval (Nat.pair b x) = Part.some (hierDiag Φ b x) := by
  have hspec := congrFun (Code.exists_code.1 <|
    Partrec.nat_iff.1 (Partrec₂.unpaired.2 (computable₂_hierDiag Φ).partrec₂)).choose_spec
    (Nat.pair b x)
  exact hspec.trans (by simp [Nat.unpaired])

private noncomputable def diagCompCode (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] (c : Code) : Code :=
  Code.comp (hierDiagCode Φ) (Code.pair c Code.id)

private lemma computable_diagCompCode (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] :
    Computable (diagCompCode Φ) :=
  (Code.primrec₂_comp.comp (Primrec.const (hierDiagCode Φ))
    (Code.primrec₂_pair.comp Primrec.id (Primrec.const Code.id))).to_comp

private lemma eval_diagCompCode_of_mem (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {c : Code} {x b : ℕ} (hb : b ∈ c.eval x) :
    hierDiag Φ b x ∈ (diagCompCode Φ c).eval x := by
  have hpair : Nat.pair b x ∈ (Code.pair c Code.id).eval x := by
    simp [Code.eval, Seq.seq, hb]
  change hierDiag Φ b x ∈ Part.bind ((Code.pair c Code.id).eval x) (fun w ↦ (hierDiagCode Φ).eval w)
  rw [Part.mem_bind_iff]
  exact ⟨Nat.pair b x, hpair, by rw [eval_hierDiagCode]; exact Part.mem_some _⟩

private lemma dom_eval_diagCompCode (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    (c : Code) (x : ℕ) (hc : (c.eval x).Dom) :
    ((diagCompCode Φ c).eval x).Dom := by
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 hc
  exact Part.dom_iff_mem.2 ⟨hierDiag Φ b x, eval_diagCompCode_of_mem Φ hb⟩

private noncomputable def localSimCost (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] (e i j : ℕ) : ℕ :=
  match evalWithinCost Φ ((ofNat Code e, i), j) with
  | Option.none => 0
  | Option.some w =>
      if w ≤ j then
        match costWithin Φ ((ofNat Code e, i), j) with
        | Option.none => 0
        | Option.some k =>
            costIfExact Φ Φ (diagCompCode Φ) (dom_eval_diagCompCode Φ) ((ofNat Code e, i), k)
      else 0

private lemma computable_localSimCost (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] :
    Computable fun p : (ℕ × ℕ) × ℕ ↦ localSimCost Φ p.1.1 p.1.2 p.2 := by
  have hargs : Computable fun p : (ℕ × ℕ) × ℕ ↦ ((ofNat Code p.1.1, p.1.2), p.2) :=
    (((Computable.ofNat Code).comp (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)).pair Computable.snd
  have hev := (computable_evalWithinCost Φ).comp hargs
  have hcw := (computable_costWithin Φ).comp hargs
  have hexact := computable_costIfExact Φ Φ (computable_diagCompCode Φ) (dom_eval_diagCompCode Φ)
  have hinner : Computable fun p : (ℕ × ℕ) × ℕ ↦
      Option.casesOn (motive := fun _ ↦ ℕ) (costWithin Φ ((ofNat Code p.1.1, p.1.2), p.2)) 0
        fun k ↦ costIfExact Φ Φ (diagCompCode Φ) (dom_eval_diagCompCode Φ)
          ((ofNat Code p.1.1, p.1.2), k) :=
    Computable.option_casesOn hcw (Computable.const 0)
      (hexact.comp
        ((((Computable.ofNat Code).comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst))).pair
          (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair Computable.snd)).to₂
  have hbranch : Computable₂ fun (p : (ℕ × ℕ) × ℕ) (w : ℕ) ↦
      cond (decide (w ≤ p.2))
        (Option.casesOn (motive := fun _ ↦ ℕ) (costWithin Φ ((ofNat Code p.1.1, p.1.2), p.2)) 0
          fun k ↦ costIfExact Φ Φ (diagCompCode Φ) (dom_eval_diagCompCode Φ)
            ((ofNat Code p.1.1, p.1.2), k)) 0 :=
    (Computable.cond
      (Primrec.nat_le.computablePred.decide.comp
        (Computable.snd.pair (Computable.snd.comp Computable.fst)))
      (hinner.comp Computable.fst) (Computable.const 0)).to₂
  refine (Computable.option_casesOn hev (Computable.const 0) hbranch).of_eq fun p ↦ ?_
  dsimp only [localSimCost]
  cases evalWithinCost Φ ((ofNat Code p.1.1, p.1.2), p.2) with
  | none => rfl
  | some w =>
    simp only [Bool.cond_decide]
    split_ifs <;> cases costWithin Φ ((ofNat Code p.1.1, p.1.2), p.2) <;> rfl

/-- Fixed monotone computable simulation envelope `hierarchyEnvelope Φ : ℕ → ℕ → ℕ` for the
Abstract Blum Time Hierarchy Theorem: dominates `y` and the `Φ`-cost of the diagonalizing code
`diagCompCode Φ (ofNat Code e)` whenever `Φ (ofNat Code e) i ≤ j` and `φ_{ofNat Code e}(i) ≤ j`
over `0 ≤ i ≤ x`, `0 ≤ j ≤ y`, `0 ≤ e ≤ i`. -/
noncomputable def hierarchyEnvelope (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] (x y : ℕ) : ℕ :=
  max y (rectMax (localSimCost Φ) x y)

/-- `hierarchyEnvelope Φ` is a total computable two-argument function. -/
theorem computable₂_hierarchyEnvelope (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] :
    Computable₂ (hierarchyEnvelope Φ) :=
  (Primrec.nat_max.to_comp.comp Computable.snd
    (computable₂_rectMax (computable_localSimCost Φ))).to₂

/-- `hierarchyEnvelope Φ` is monotone in both arguments. -/
@[gcongr]
theorem hierarchyEnvelope_mono {Φ : Code → ℕ →. ℕ} [IsBlumMeasure Φ]
    {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    hierarchyEnvelope Φ x₁ y₁ ≤ hierarchyEnvelope Φ x₂ y₂ :=
  max_le_max hy (rectMax_mono (localSimCost Φ) hx hy)

/-- `hierarchyEnvelope Φ x y` is at least `y`. -/
theorem le_hierarchyEnvelope_right (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] (x y : ℕ) :
    y ≤ hierarchyEnvelope Φ x y :=
  le_max_left y _

private lemma le_hierarchyEnvelope_of_diag_cost {Φ : Code → ℕ →. ℕ} [IsBlumMeasure Φ]
    {c : Code} {x y w k m : ℕ} (hx : encode c ≤ x) (hw_eval : w ∈ c.eval x) (hw_le : w ≤ y)
    (hk_mem : k ∈ Φ c x) (hk_le : k ≤ y) (hm_mem : m ∈ Φ (diagCompCode Φ c) x) :
    m ≤ hierarchyEnvelope Φ x y := by
  have hev : evalWithinCost Φ ((ofNat Code (encode c), x), y) = Option.some w := by
    rw [ofNat_encode]
    exact evalWithinCost_eq_some_iff.2 ⟨⟨k, hk_le, hk_mem⟩, hw_eval⟩
  have hcw : costWithin Φ ((ofNat Code (encode c), x), y) = Option.some k := by
    rw [ofNat_encode]
    exact costWithin_eq_some_iff.2 ⟨hk_le, hk_mem⟩
  have hex : costIfExact Φ Φ (diagCompCode Φ) (dom_eval_diagCompCode Φ)
      ((ofNat Code (encode c), x), k) = m := by
    rw [ofNat_encode]
    exact costIfExact_eq_of_mem hk_mem hm_mem
  have hloc : localSimCost Φ (encode c) x y = m := by
    simp only [localSimCost, hev, hw_le, ↓reduceIte, hcw, hex]
  exact (hloc ▸ le_rectMax (localSimCost Φ) hx le_rfl le_rfl).trans (le_max_right y _)

/-- **Abstract Blum Time Hierarchy Theorem** (predicate witness): for any Blum complexity measure
`Φ`, any total bound `t : ℕ → ℕ`, and any code `c_t` computing `t`, setting
`T x := hierarchyEnvelope Φ x (max (t x) (codeCost Φ c_t _ x))`,
there exists a computable predicate `P : Set ℕ` with `P ∈ predComplexityClass Φ T` and
`P ∉ predComplexityClass Φ t`. -/
theorem exists_mem_predComplexityClass_sdiff (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {t : ℕ → ℕ} {c_t : Code} (hc_t : ∀ x, t x ∈ c_t.eval x) :
    let T := fun x ↦ hierarchyEnvelope Φ x
      (max (t x) (codeCost Φ c_t (fun z ↦ Part.dom_iff_mem.2 ⟨t z, hc_t z⟩) x))
    ∃ P : Set ℕ, ComputablePred (· ∈ P) ∧
      P ∈ predComplexityClass Φ T ∧ P ∉ predComplexityClass Φ t := by
  intro T
  let P : Set ℕ := {x | hierDiag Φ (t x) x = 1}
  have hchar : ∀ x, predChar P x = hierDiag Φ (t x) x := fun x ↦ by
    rcases hierDiag_eq_zero_or_one Φ (t x) x with h0 | h1
    · rw [predChar_of_notMem (by simp [P, h0]), h0]
    · rw [predChar_of_mem h1, h1]
  have hd_eval : ∀ x, predChar P x ∈ (diagCompCode Φ c_t).eval x := fun x ↦ by
    rw [hchar x]
    exact eval_diagCompCode_of_mem Φ (hc_t x)
  have hd_dom : ∀ x, ((diagCompCode Φ c_t).eval x).Dom :=
    fun x ↦ Part.dom_iff_mem.2 ⟨predChar P x, hd_eval x⟩
  have hPT : P ∈ predComplexityClass Φ T := by
    rw [mem_predComplexityClass_iff, mem_complexityClass_iff]
    refine ⟨diagCompCode Φ c_t, hd_eval, runsWithinAE_iff.2 ⟨hd_dom, encode c_t, fun x hx ↦ ?_⟩⟩
    obtain ⟨m, hm⟩ := (IsBlumMeasure.mem_dom_iff Φ).2 (hd_dom x)
    exact ⟨m, le_hierarchyEnvelope_of_diag_cost hx (hc_t x) (le_max_left _ _)
      (codeCost_mem Φ c_t (fun z ↦ Part.dom_iff_mem.2 ⟨t z, hc_t z⟩) x) (le_max_right _ _) hm, hm⟩
  have hPnot : P ∉ predComplexityClass Φ t := by
    intro hPt
    obtain ⟨c, hc_eval, hrun⟩ := mem_complexityClass_iff.1 (mem_predComplexityClass_iff.1 hPt)
    obtain ⟨_, N, hN⟩ := runsWithinAE_iff.1 hrun
    let x₀ : ℕ := Nat.pair (encode c) N
    obtain ⟨k, hkt, hk⟩ := hN x₀ (Nat.right_le_pair (encode c) N)
    have hev : evalWithinCost Φ ((ofNat Code x₀.unpair.1, x₀), t x₀) =
        Option.some (predChar P x₀) := by
      rw [Nat.unpair_pair, ofNat_encode]
      exact evalWithinCost_eq_some_iff.2 ⟨⟨k, hkt, hk⟩, hc_eval x₀⟩
    have hdiag : predChar P x₀ = hierDiag Φ (t x₀) x₀ := hchar x₀
    dsimp only [hierDiag] at hdiag
    rw [hev] at hdiag
    rcases predChar_eq_one_or_zero P x₀ with h1 | h0
    · rw [h1] at hdiag; cases hdiag
    · rw [h0] at hdiag; cases hdiag
  exact ⟨P, computablePred_of_mem_predComplexityClass hPT, hPT, hPnot⟩

/-- Strict predicate-class hierarchy `Pred_Φ(t) ⊂ Pred_Φ(T)` for any code `c_t` computing `t`. -/
theorem predComplexityClass_ssubset_hierarchyEnvelope (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {t : ℕ → ℕ} {c_t : Code} (hc_t : ∀ x, t x ∈ c_t.eval x) :
    predComplexityClass Φ t ⊂
      predComplexityClass Φ (fun x ↦ hierarchyEnvelope Φ x
        (max (t x) (codeCost Φ c_t (fun z ↦ Part.dom_iff_mem.2 ⟨t z, hc_t z⟩) x))) := by
  have hsub := predComplexityClass_mono (Φ := Φ) (s := t)
    (t := fun x ↦ hierarchyEnvelope Φ x
      (max (t x) (codeCost Φ c_t (fun z ↦ Part.dom_iff_mem.2 ⟨t z, hc_t z⟩) x)))
    fun x ↦ (le_max_left (t x) _).trans (le_hierarchyEnvelope_right Φ x _)
  obtain ⟨P, _, hPT, hPnot⟩ := exists_mem_predComplexityClass_sdiff Φ hc_t
  exact Set.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ hPnot (heq ▸ hPT)⟩

/-- Strict function-class hierarchy `Comp_Φ(t) ⊂ Comp_Φ(T)` for any code `c_t` computing `t`. -/
theorem complexityClass_ssubset_hierarchyEnvelope (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {t : ℕ → ℕ} {c_t : Code} (hc_t : ∀ x, t x ∈ c_t.eval x) :
    complexityClass Φ t ⊂
      complexityClass Φ (fun x ↦ hierarchyEnvelope Φ x
        (max (t x) (codeCost Φ c_t (fun z ↦ Part.dom_iff_mem.2 ⟨t z, hc_t z⟩) x))) := by
  have hsub := complexityClass_mono (Φ := Φ) (s := t)
    (t := fun x ↦ hierarchyEnvelope Φ x
      (max (t x) (codeCost Φ c_t (fun z ↦ Part.dom_iff_mem.2 ⟨t z, hc_t z⟩) x)))
    fun x ↦ (le_max_left (t x) _).trans (le_hierarchyEnvelope_right Φ x _)
  obtain ⟨P, _, hPT, hPnot⟩ := exists_mem_predComplexityClass_sdiff Φ hc_t
  rw [mem_predComplexityClass_iff] at hPT hPnot
  exact Set.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ hPnot (heq ▸ hPT)⟩

/-- Existential summary of the Abstract Blum Time Hierarchy Theorem: every Blum complexity measure
`Φ` admits a monotone total computable simulation envelope `S : ℕ → ℕ → ℕ` yielding strict
predicate and function complexity-class separations above every total computable bound. -/
theorem exists_computable₂_hierarchyEnvelope (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] :
    ∃ S : ℕ → ℕ → ℕ,
      Computable₂ S ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → S x₁ y₁ ≤ S x₂ y₂) ∧
      ∀ (t : ℕ → ℕ) (c_t : Code) (hc_t : ∀ x, t x ∈ c_t.eval x),
        let T := fun x ↦ S x
          (max (t x) (codeCost Φ c_t (fun z ↦ Part.dom_iff_mem.2 ⟨t z, hc_t z⟩) x))
        (∃ P : Set ℕ, ComputablePred (· ∈ P) ∧
          P ∈ predComplexityClass Φ T ∧ P ∉ predComplexityClass Φ t) ∧
        predComplexityClass Φ t ⊂ predComplexityClass Φ T ∧
        complexityClass Φ t ⊂ complexityClass Φ T :=
  ⟨hierarchyEnvelope Φ, computable₂_hierarchyEnvelope Φ,
    fun _ _ _ _ hx hy ↦ hierarchyEnvelope_mono hx hy,
    fun _ _ hc_t ↦ ⟨exists_mem_predComplexityClass_sdiff Φ hc_t,
      predComplexityClass_ssubset_hierarchyEnvelope Φ hc_t,
      complexityClass_ssubset_hierarchyEnvelope Φ hc_t⟩⟩

/-- **Honest Hierarchy Corollary** (`Pred_Φ`): if `t` is `H`-honest in `Φ`, then setting
`U x := hierarchyEnvelope Φ x (max (t x) (H x (t x)))` yields
`predComplexityClass Φ t ⊂ predComplexityClass Φ U`. -/
theorem predComplexityClass_ssubset_of_isHonestIn (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {H : ℕ → ℕ → ℕ} {t : ℕ → ℕ} (ht : IsHonestIn Φ H t) :
    predComplexityClass Φ t ⊂
      predComplexityClass Φ (fun x ↦ hierarchyEnvelope Φ x (max (t x) (H x (t x)))) := by
  obtain ⟨c_t, hc_t, N₁, hN₁⟩ := isHonestIn_iff.1 ht
  let hdom : ∀ z, (c_t.eval z).Dom := fun z ↦ Part.dom_iff_mem.2 ⟨t z, hc_t z⟩
  let T := fun x ↦ hierarchyEnvelope Φ x (max (t x) (codeCost Φ c_t hdom x))
  let U := fun x ↦ hierarchyEnvelope Φ x (max (t x) (H x (t x)))
  have hTU : predComplexityClass Φ T ⊆ predComplexityClass Φ U := by
    refine predComplexityClass_mono_ae ⟨N₁, fun x hx ↦ ?_⟩
    obtain ⟨k, hkH, hk⟩ := hN₁ x hx
    have hceq : codeCost Φ c_t hdom x = k := codeCost_eq_iff.2 hk
    exact hierarchyEnvelope_mono le_rfl (max_le_max le_rfl (hceq ▸ hkH))
  exact (predComplexityClass_ssubset_hierarchyEnvelope Φ hc_t).trans_subset hTU

/-- **Honest Hierarchy Corollary** (`Comp_Φ`): if `t` is `H`-honest in `Φ`, then setting
`U x := hierarchyEnvelope Φ x (max (t x) (H x (t x)))` yields
`complexityClass Φ t ⊂ complexityClass Φ U`. -/
theorem complexityClass_ssubset_of_isHonestIn (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {H : ℕ → ℕ → ℕ} {t : ℕ → ℕ} (ht : IsHonestIn Φ H t) :
    complexityClass Φ t ⊂
      complexityClass Φ (fun x ↦ hierarchyEnvelope Φ x (max (t x) (H x (t x)))) := by
  obtain ⟨c_t, hc_t, N₁, hN₁⟩ := isHonestIn_iff.1 ht
  let hdom : ∀ z, (c_t.eval z).Dom := fun z ↦ Part.dom_iff_mem.2 ⟨t z, hc_t z⟩
  let T := fun x ↦ hierarchyEnvelope Φ x (max (t x) (codeCost Φ c_t hdom x))
  let U := fun x ↦ hierarchyEnvelope Φ x (max (t x) (H x (t x)))
  have hTU : complexityClass Φ T ⊆ complexityClass Φ U := by
    refine complexityClass_mono_ae ⟨N₁, fun x hx ↦ ?_⟩
    obtain ⟨k, hkH, hk⟩ := hN₁ x hx
    have hceq : codeCost Φ c_t hdom x = k := codeCost_eq_iff.2 hk
    exact hierarchyEnvelope_mono le_rfl (max_le_max le_rfl (hceq ▸ hkH))
  exact (complexityClass_ssubset_hierarchyEnvelope Φ hc_t).trans_subset hTU

end AbstractHierarchy

end PaperLib.Computability
