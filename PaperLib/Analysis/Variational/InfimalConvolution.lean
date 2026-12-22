/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition

/-!
# Infimal Convolution, Epigraphical Addition, and Fenchel Duality

Dual to pointwise addition of functionals on a dual pair is infimal convolution on the primal
additive group: geometrically it corresponds to Minkowski addition of strict real epigraphs, and
under Legendre–Fenchel conjugation it transforms into pointwise addition of conjugates. Because
extended addition on `EReal` totalizes `⊥ + ⊤ = ⊥`, algebraic, epigraphical, and duality
identities are proved with explicit non-degeneracy guards.

## Main declarations

* `TauCeti.erealIndicator`: indicator functional `ι_s : E → EReal` (`0` on `s`, `⊤` outside `s`),
  with characterizations of `TauCeti.IsProper`, real-epigraph convexity, and lower semicontinuity.
* `TauCeti.infimalConv`, `TauCeti.IsExactInfimalConvAt`, `TauCeti.IsExactInfimalConv`: infimal
  convolution `(f □ g)(x) = ⨅ y, (f y + g (x - y))` and attainment predicates.
* `TauCeti.infimalConv_comm`, `TauCeti.infimalConv_erealIndicator_singleton`,
  `TauCeti.infimalConv_erealIndicator_zero`, `TauCeti.erealIndicator_zero_infimalConv`,
  `TauCeti.infimalConv_assoc`, `TauCeti.infimalConv_assoc_of_bddBelow`, `TauCeti.iInf_infimalConv`,
  `TauCeti.iInf_infimalConv_of_isProper`, `TauCeti.iInf_infimalConv_of_bddBelow`: monoid laws and
  global infimum additivity.
* `TauCeti.strictEpigraph`, `TauCeti.strictEpigraph_infimalConv`,
  `TauCeti.convex_epigraph_infimalConv`: strict epigraph Minkowski sum and convexity preservation.
* `TauCeti.IsProper.fenchelConjugate_ne_bot`, `TauCeti.fenchelConjugate_infimalConv`,
  `TauCeti.mem_subdifferential_infimalConv_iff`, `TauCeti.subdifferential_infimalConv_eq_inter`:
  Legendre–Fenchel conjugate additivity and exact subdifferential intersection on dual pairs.
* `TauCeti.moreauYosida_eq_infimalConv` and `TauCeti.isExactInfimalConvAt_proximalMap`: bridges to
  Moreau–Yosida approximations, resolvents, and Hilbert proximal operators.
* `TauCeti.exists_isExactInfimalConv_and_not_at` and
  `TauCeti.exists_isProper_convex_not_isExactInfimalConv`: `[Nontrivial]` witnesses.

## References

* Alexander Mielke, *Non-equilibrium steady states as saddle points and EDP-convergence for
  slow-fast gradient systems*, arXiv:2303.07175 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped NNReal Pointwise

namespace TauCeti

/-! ### Private `EReal` lattice and arithmetic helpers -/

section ERealHelpers
private lemma add_iInf_of_ne_bot {ι : Sort*} {a : EReal} {u : ι → EReal}
    (ha : a ≠ ⊥) (hu : (⨅ i, u i) ≠ ⊥) : a + (⨅ i, u i) = ⨅ i, (a + u i) := by
  refine le_antisymm (le_iInf fun i ↦ add_le_add le_rfl (iInf_le u i))
    (EReal.le_add_of_forall_gt (.inl ha) (.inr hu) fun a' ha' b' hb' ↦ ?_)
  obtain ⟨i, hi⟩ := iInf_lt_iff.1 hb'
  exact (iInf_le (fun j ↦ a + u j) i).trans (add_le_add ha'.le hi.le)

private lemma iInf_add_of_ne_bot {ι : Sort*} {u : ι → EReal} {a : EReal}
    (hu : (⨅ i, u i) ≠ ⊥) (ha : a ≠ ⊥) : (⨅ i, u i) + a = ⨅ i, (u i + a) := by
  simpa only [add_comm _ a] using add_iInf_of_ne_bot ha hu

private lemma iInf_add_iInf {ι κ : Sort*} {u : ι → EReal} {v : κ → EReal}
    (h₁ : (⨅ i, u i) ≠ ⊥ ∨ (⨅ j, v j) ≠ ⊤) (h₂ : (⨅ i, u i) ≠ ⊤ ∨ (⨅ j, v j) ≠ ⊥) :
    (⨅ i, ⨅ j, (u i + v j)) = (⨅ i, u i) + (⨅ j, v j) := by
  refine le_antisymm (EReal.le_add_of_forall_gt h₁ h₂ fun a ha b hb ↦ ?_)
    (le_iInf fun i ↦ le_iInf fun j ↦ add_le_add (iInf_le u i) (iInf_le v j))
  obtain ⟨i, hi⟩ := iInf_lt_iff.1 ha; obtain ⟨j, hj⟩ := iInf_lt_iff.1 hb
  exact (iInf_le _ i).trans ((iInf_le _ j).trans (add_le_add hi.le hj.le))

private lemma iSup_add_iSup {ι κ : Sort*} (u : ι → EReal) (v : κ → EReal) :
    (⨆ i, ⨆ j, (u i + v j)) = (⨆ i, u i) + (⨆ j, v j) := by
  refine le_antisymm (iSup_le fun i ↦ iSup_le fun j ↦ add_le_add (le_iSup u i) (le_iSup v j))
    (EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_)
  obtain ⟨i, hi⟩ := lt_iSup_iff.1 ha; obtain ⟨j, hj⟩ := lt_iSup_iff.1 hb
  exact (add_le_add hi.le hj.le).trans
    ((le_iSup _ j).trans (le_iSup (fun i' ↦ ⨆ j', (u i' + v j')) i))

private lemma coe_sub_iInf {ι : Sort*} (r : ℝ) (u : ι → EReal) :
    (r : EReal) - (⨅ i, u i) = ⨆ i, ((r : EReal) - u i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.sub_le_sub le_rfl (iInf_le u i))
  rw [EReal.coe_sub_le_comm]
  exact le_iInf fun i ↦ EReal.coe_sub_le_comm.1 (le_iSup (fun j ↦ (r : EReal) - u j) i)

private lemma coe_add_sub_add {a b : ℝ} {u v : EReal} (hu : u ≠ ⊥) (hv : v ≠ ⊥) :
    ((a + b : ℝ) : EReal) - (u + v) = ((a : EReal) - u) + ((b : EReal) - v) := by
  induction u with
  | bot => exact (hu rfl).elim
  | coe r =>
    induction v with
    | bot => exact (hv rfl).elim
    | coe s => norm_cast; ring
    | top => simp
  | top => rw [EReal.top_add_of_ne_bot hv, EReal.sub_top, EReal.sub_top, EReal.bot_add]

private lemma add_eq_coe_add_iff_of_le {a b : ℝ} {u v : EReal}
    (hu : (a : EReal) ≤ u) (hv : (b : EReal) ≤ v) :
    u + v = ((a + b : ℝ) : EReal) ↔ u = (a : EReal) ∧ v = (b : EReal) := by
  refine ⟨fun h ↦ ?_, fun ⟨hu', hv'⟩ ↦ by rw [hu', hv', ← EReal.coe_add]⟩
  have hu_bot : u ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot a) hu
  have hv_bot : v ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot b) hv
  have hu_top : u ≠ ⊤ := fun hut ↦ EReal.coe_ne_top _ ((EReal.top_add_of_ne_bot hv_bot).symm.trans
    (hut ▸ h)).symm
  have hv_top : v ≠ ⊤ := fun hvt ↦ EReal.coe_ne_top _ ((EReal.add_top_of_ne_bot hu_bot).symm.trans
    (hvt ▸ h)).symm
  lift u to ℝ using ⟨hu_top, hu_bot⟩; lift v to ℝ using ⟨hv_top, hv_bot⟩
  norm_cast at hu hv h ⊢; exact ⟨by linarith, by linarith⟩
end ERealHelpers

/-! ### Extended-real indicator functionals -/

section IndicatorBasic
variable {E : Type*}

/-- The extended-real *indicator functional* `ι_s : E → EReal` (`0` on `s` and `⊤` outside `s`). -/
def erealIndicator (s : Set E) (x : E) : EReal := by classical exact if x ∈ s then 0 else ⊤

/-- The defining `ite` formula of `erealIndicator`. -/
theorem erealIndicator_def (s : Set E) (x : E) :
    erealIndicator s x = @ite EReal (x ∈ s) (Classical.propDecidable _) 0 ⊤ := (rfl)

/-- On `s`, `erealIndicator s` evaluates to `0`. -/
@[simp, grind =] theorem erealIndicator_of_mem {s : Set E} {x : E} (hx : x ∈ s) :
    erealIndicator s x = 0 := by rw [erealIndicator_def]; exact ite_eq_left hx

/-- Outside `s`, `erealIndicator s` evaluates to `⊤`. -/
@[simp, grind =] theorem erealIndicator_of_notMem {s : Set E} {x : E} (hx : x ∉ s) :
    erealIndicator s x = ⊤ := by rw [erealIndicator_def]; exact ite_eq_right hx

/-- The indicator functional never takes the value `⊥`. -/
@[simp] theorem erealIndicator_ne_bot (s : Set E) (x : E) : erealIndicator s x ≠ ⊥ := by
  by_cases hx : x ∈ s <;> simp [hx]

/-- The indicator functional is everywhere nonnegative. -/
theorem erealIndicator_nonneg (s : Set E) (x : E) : 0 ≤ erealIndicator s x := by
  by_cases hx : x ∈ s <;> simp [hx]

/-- `erealIndicator s x = 0` holds if and only if `x ∈ s`. -/
@[simp, grind =] theorem erealIndicator_eq_zero_iff {s : Set E} {x : E} :
    erealIndicator s x = 0 ↔ x ∈ s := by by_cases hx : x ∈ s <;> simp [hx]

/-- `erealIndicator s x = ⊤` holds if and only if `x ∉ s`. -/
@[simp, grind =] theorem erealIndicator_eq_top_iff {s : Set E} {x : E} :
    erealIndicator s x = ⊤ ↔ x ∉ s := by by_cases hx : x ∈ s <;> simp [hx]

private lemma erealIndicator_ne_top_iff {s : Set E} {x : E} :
    erealIndicator s x ≠ ⊤ ↔ x ∈ s := by rw [ne_eq, erealIndicator_eq_top_iff, not_not]

private lemma erealIndicator_le_zero_iff {s : Set E} {x : E} :
    erealIndicator s x ≤ 0 ↔ x ∈ s := by by_cases hx : x ∈ s <;> simp [hx]

/-- The indicator functional of `Set.univ` is identically `0`. -/
theorem erealIndicator_univ : erealIndicator (univ : Set E) = 0 := funext fun x ↦ by simp

/-- The indicator functional of `∅` is identically `⊤`. -/
theorem erealIndicator_empty : erealIndicator (∅ : Set E) = ⊤ := funext fun x ↦ by simp

/-- Larger sets have pointwise smaller indicator functionals. -/
@[gcongr] theorem erealIndicator_anti {s t : Set E} (hst : s ⊆ t) :
    erealIndicator t ≤ erealIndicator s := fun x ↦ by
  classical exact if hx : x ∈ s then by simp [hx, hst hx] else by simp [hx]

/-- An indicator functional `erealIndicator s` is proper if and only if `s` is nonempty. -/
-- Not `@[simp]`: `isProper_iff` already rewrites the left-hand side (`simpNF`).
@[grind =] theorem isProper_erealIndicator_iff {s : Set E} :
    IsProper (erealIndicator s) ↔ s.Nonempty := by
  rw [isProper_iff]; simp [erealIndicator_ne_bot, Set.Nonempty]
end IndicatorBasic

section IndicatorConvex
variable {E : Type*} [AddCommMonoid E] [SMul ℝ E]

/-- The real epigraph of `erealIndicator s` is convex if and only if `s` is convex. -/
@[simp] theorem convex_epigraph_erealIndicator_iff {s : Set E} :
    Convex ℝ {p : E × ℝ | erealIndicator s p.1 ≤ p.2} ↔ Convex ℝ s := by
  constructor
  · intro h x hx y hy a b ha hb hab
    have hx' : ((x, (0 : ℝ)) : E × ℝ) ∈ {p : E × ℝ | erealIndicator s p.1 ≤ p.2} := by simp [hx]
    have hy' : ((y, (0 : ℝ)) : E × ℝ) ∈ {p : E × ℝ | erealIndicator s p.1 ≤ p.2} := by simp [hy]
    simpa [erealIndicator_le_zero_iff] using h hx' hy' ha hb hab
  · intro hs p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq] at hp₁ hp₂ ⊢
    have hx₁ : p₁.1 ∈ s := erealIndicator_ne_top_iff.1
      (ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₁)
    have hx₂ : p₂.1 ∈ s := erealIndicator_ne_top_iff.1
      (ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₂)
    rw [erealIndicator_of_mem hx₁, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp₁
    rw [erealIndicator_of_mem hx₂, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp₂
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      erealIndicator_of_mem (hs hx₁ hx₂ ha hb hab), ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂)
end IndicatorConvex

section IndicatorTopology
variable {E : Type*} [TopologicalSpace E]

/-- `erealIndicator s` is lower semicontinuous if and only if `s` is closed. -/
@[simp] theorem lowerSemicontinuous_erealIndicator_iff {s : Set E} :
    LowerSemicontinuous (erealIndicator s) ↔ IsClosed s := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  refine ⟨fun h ↦ (show erealIndicator s ⁻¹' Iic (0 : EReal) = s by
      ext x; simp [erealIndicator_le_zero_iff]) ▸ h 0, fun hs y ↦ ?_⟩
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · simp [isClosed_univ]
  · by_cases hy0 : 0 ≤ y
    · exact (show erealIndicator s ⁻¹' Iic y = s by
        ext x; by_cases hx : x ∈ s <;> simp [hx, hy0, hy_top]).symm ▸ hs
    · refine (show erealIndicator s ⁻¹' Iic y = ∅ by
        ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        exact fun hle ↦ hy0 ((erealIndicator_nonneg s x).trans hle)).symm ▸ isClosed_empty
end IndicatorTopology

/-! ### Strict real epigraphs -/

section StrictEpigraphBasic
variable {E : Type*}

/-- The *strict real epigraph* `{(x, r) ∈ E × ℝ | k x < r}` of `k : E → EReal`. -/
def strictEpigraph (k : E → EReal) : Set (E × ℝ) := {p : E × ℝ | k p.1 < p.2}

/-- The defining set-comprehension of `strictEpigraph`. -/
theorem strictEpigraph_def (k : E → EReal) : strictEpigraph k = {p : E × ℝ | k p.1 < p.2} := (rfl)

/-- Membership in `strictEpigraph k` means `k p.1 < p.2`. -/
@[simp, grind =] theorem mem_strictEpigraph_iff {k : E → EReal} {p : E × ℝ} :
    p ∈ strictEpigraph k ↔ k p.1 < p.2 := (Iff.rfl)

/-- Pointwise larger functionals have smaller strict real epigraphs. -/
@[gcongr] theorem strictEpigraph_anti {k₁ k₂ : E → EReal} (h : k₁ ≤ k₂) :
    strictEpigraph k₂ ⊆ strictEpigraph k₁ := fun p hp ↦ (h p.1).trans_lt hp

/-- The strict real epigraph of `⊤` is empty. -/
@[simp] theorem strictEpigraph_top : strictEpigraph (⊤ : E → EReal) = ∅ := by ext p; simp

/-- The strict real epigraph of `⊥` is `Set.univ`. -/
@[simp] theorem strictEpigraph_bot : strictEpigraph (⊥ : E → EReal) = univ := by ext p; simp
end StrictEpigraphBasic

section StrictEpigraphConvex
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- `strictEpigraph k` is convex if and only if `{p : E × ℝ | k p.1 ≤ p.2}` is convex. -/
theorem convex_strictEpigraph_iff {k : E → EReal} :
    Convex ℝ (strictEpigraph k) ↔ Convex ℝ {p : E × ℝ | k p.1 ≤ p.2} := by
  constructor
  · intro hk p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp₁ hp₂ ⊢
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rw [EReal.coe_lt_coe_iff] at hz
    set ε := z - (a * p₁.2 + b * p₂.2)
    have hε : 0 < ε := sub_pos.2 hz
    have hq₁ : (p₁.1, p₁.2 + ε) ∈ strictEpigraph k :=
      hp₁.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right p₁.2 hε))
    have hq₂ : (p₂.1, p₂.2 + ε) ∈ strictEpigraph k :=
      hp₂.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right p₂.2 hε))
    have hcomb := hk hq₁ hq₂ ha hb hab
    rw [mem_strictEpigraph_iff] at hcomb
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hcomb
    have hlin : a * (p₁.2 + ε) + b * (p₂.2 + ε) = z := by
      have : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
      simp only [ε] at this ⊢; linarith
    exact (hlin ▸ hcomb).le
  · intro hk p₁ hp₁ p₂ hp₂ a b ha hb hab
    rw [mem_strictEpigraph_iff] at hp₁ hp₂ ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hp₂
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hp₁
    obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := EReal.exists_between_coe_real hp₁
    obtain ⟨r₂, hr₂_gt, hr₂_lt⟩ := EReal.exists_between_coe_real hp₂
    rw [EReal.coe_lt_coe_iff] at hr₁_lt hr₂_lt
    have hcomb := hk (x := (p₁.1, r₁)) (y := (p₂.1, r₂)) hr₁_gt.le hr₂_gt.le ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hcomb ⊢
    exact hcomb.trans_lt (EReal.coe_lt_coe_iff.2 (add_lt_add
      (mul_lt_mul_of_pos_left hr₁_lt ha_pos) (mul_lt_mul_of_pos_left hr₂_lt hb_pos)))
end StrictEpigraphConvex

/-! ### Infimal convolution, exactness, and algebraic monoid laws -/

section InfimalConvolutionGroup
variable {E : Type*} [AddCommGroup E]

/-- The *infimal convolution* `(f □ g)(x) = ⨅ y : E, (f y + g (x - y))` on an `AddCommGroup E`. -/
def infimalConv (f g : E → EReal) (x : E) : EReal := ⨅ y : E, (f y + g (x - y))

/-- The function-level defining formula of `infimalConv`. -/
theorem infimalConv_def (f g : E → EReal) :
    infimalConv f g = fun x ↦ ⨅ y : E, (f y + g (x - y)) := (rfl)

/-- The pointwise defining formula of `infimalConv`. -/
theorem infimalConv_apply (f g : E → EReal) (x : E) :
    infimalConv f g x = ⨅ y : E, (f y + g (x - y)) := (rfl)

/-- Upper bound on `infimalConv f g x` from any decomposition `x = y + (x - y)`. -/
theorem infimalConv_le (f g : E → EReal) (x y : E) : infimalConv f g x ≤ f y + g (x - y) :=
  iInf_le (fun y ↦ f y + g (x - y)) y

/-- A lower bound for `infimalConv f g x` is a lower bound for `f y + g (x - y)` at every `y`. -/
theorem le_infimalConv_iff {f g : E → EReal} {x : E} {c : EReal} :
    c ≤ infimalConv f g x ↔ ∀ y, c ≤ f y + g (x - y) := le_iInf_iff

private lemma infimalConv_lt_iff {f g : E → EReal} {x : E} {c : EReal} :
    infimalConv f g x < c ↔ ∃ y, f y + g (x - y) < c := by rw [infimalConv_apply, iInf_lt_iff]

/-- Infimal convolution is monotone in both functional arguments. -/
@[gcongr] theorem infimalConv_mono {f₁ f₂ g₁ g₂ : E → EReal} (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    infimalConv f₁ g₁ ≤ infimalConv f₂ g₂ :=
  fun x ↦ iInf_mono fun y ↦ add_le_add (hf y) (hg (x - y))

/-- If `infimalConv f g x ≠ ⊥` at even one point `x`, then `f` never takes the value `⊥`. -/
theorem ne_bot_left_of_infimalConv_ne_bot {f g : E → EReal} {x : E}
    (h : infimalConv f g x ≠ ⊥) (y : E) : f y ≠ ⊥ :=
  fun hy ↦ h (le_bot_iff.1 (by simpa [hy] using infimalConv_le f g x y))

/-- If `infimalConv f g x ≠ ⊥` at even one point `x`, then `g` never takes the value `⊥`. -/
theorem ne_bot_right_of_infimalConv_ne_bot {f g : E → EReal} {x : E}
    (h : infimalConv f g x ≠ ⊥) (y : E) : g y ≠ ⊥ := fun hy ↦ h <| le_bot_iff.1 <| by
  have hle := infimalConv_le f g x (x - y)
  rwa [sub_sub_cancel, hy, EReal.add_bot] at hle

/-- If `f y ≠ ⊤` and `g z ≠ ⊤`, then `infimalConv f g (y + z) ≠ ⊤`. -/
theorem infimalConv_ne_top_of_ne_top {f g : E → EReal} {y z : E}
    (hy : f y ≠ ⊤) (hz : g z ≠ ⊤) : infimalConv f g (y + z) ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.add_ne_top hy hz)
    (by simpa only [add_sub_cancel_left] using infimalConv_le f g (y + z) y)

/-- `infimalConv f g` is *exact at `x` via `z`* when `infimalConv f g x = f z + g (x - z)`. -/
def IsExactInfimalConvAt (f g : E → EReal) (x z : E) : Prop := infimalConv f g x = f z + g (x - z)

/-- Defining condition for `IsExactInfimalConvAt`. -/
theorem isExactInfimalConvAt_def (f g : E → EReal) (x z : E) :
    IsExactInfimalConvAt f g x z ↔ infimalConv f g x = f z + g (x - z) := (Iff.rfl)

/-- `IsExactInfimalConvAt f g x z` holds iff `infimalConv f g x = f z + g (x - z)`. -/
@[simp, grind =] theorem isExactInfimalConvAt_iff {f g : E → EReal} {x z : E} :
    IsExactInfimalConvAt f g x z ↔ infimalConv f g x = f z + g (x - z) := (Iff.rfl)

/-- `IsExactInfimalConvAt f g x z` holds iff `f z + g (x - z)` minimizes `y ↦ f y + g (x - y)`. -/
theorem isExactInfimalConvAt_iff_forall_le {f g : E → EReal} {x z : E} :
    IsExactInfimalConvAt f g x z ↔ ∀ y, f z + g (x - z) ≤ f y + g (x - y) := by
  rw [isExactInfimalConvAt_iff]
  exact ⟨fun h y ↦ h ▸ infimalConv_le f g x y,
    fun h ↦ le_antisymm (infimalConv_le f g x z) (le_infimalConv_iff.2 h)⟩

/-- `infimalConv f g` is *exact at `x`* if some `z : E` satisfies `IsExactInfimalConvAt f g x z`. -/
def IsExactInfimalConv (f g : E → EReal) (x : E) : Prop := ∃ z, IsExactInfimalConvAt f g x z

/-- Defining condition for `IsExactInfimalConv`. -/
theorem isExactInfimalConv_def (f g : E → EReal) (x : E) :
    IsExactInfimalConv f g x ↔ ∃ z, IsExactInfimalConvAt f g x z := (Iff.rfl)

/-- `IsExactInfimalConv f g x` holds iff `∃ z, infimalConv f g x = f z + g (x - z)`. -/
@[simp, grind =] theorem isExactInfimalConv_iff {f g : E → EReal} {x : E} :
    IsExactInfimalConv f g x ↔ ∃ z, infimalConv f g x = f z + g (x - z) := by
  simp [isExactInfimalConv_def]

/-- Attainment of `infimalConv f g x` at `z` implies `IsExactInfimalConv f g x`. -/
theorem IsExactInfimalConvAt.isExactInfimalConv {f g : E → EReal} {x z : E}
    (h : IsExactInfimalConvAt f g x z) : IsExactInfimalConv f g x := ⟨z, h⟩

/-- Pointwise commutativity of infimal convolution. -/
theorem infimalConv_comm_apply (f g : E → EReal) (x : E) :
    infimalConv f g x = infimalConv g f x := by
  rw [infimalConv_apply, infimalConv_apply, ← (Equiv.subLeft x).iInf_comp]
  exact iInf_congr fun y ↦ by simp [sub_sub_cancel, add_comm]

/-- **Commutativity of infimal convolution**: `infimalConv f g = infimalConv g f`. -/
theorem infimalConv_comm (f g : E → EReal) : infimalConv f g = infimalConv g f :=
  funext (infimalConv_comm_apply f g)

/-- Symmetry of `IsExactInfimalConvAt` under `z ↦ x - z`. -/
theorem isExactInfimalConvAt_comm {f g : E → EReal} {x z : E} :
    IsExactInfimalConvAt f g x z ↔ IsExactInfimalConvAt g f x (x - z) := by
  rw [isExactInfimalConvAt_iff, isExactInfimalConvAt_iff, infimalConv_comm_apply, sub_sub_cancel,
    add_comm]

/-- Symmetry of `IsExactInfimalConv` in `(f, g)`. -/
theorem isExactInfimalConv_comm {f g : E → EReal} {x : E} :
    IsExactInfimalConv f g x ↔ IsExactInfimalConv g f x :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨x - z, isExactInfimalConvAt_comm.1 hz⟩,
    fun ⟨z, hz⟩ ↦ ⟨x - z, isExactInfimalConvAt_comm.1 hz⟩⟩

/-- Convolving a functional `f` that never takes `⊥` with `erealIndicator {a}` translates `f` by
`a`: `infimalConv f (erealIndicator {a}) x = f (x - a)`. -/
theorem infimalConv_erealIndicator_singleton {f : E → EReal} (hf : ∀ y, f y ≠ ⊥) (a x : E) :
    infimalConv f (erealIndicator {a}) x = f (x - a) := by
  refine le_antisymm ?_ (le_infimalConv_iff.2 fun y ↦ ?_)
  · simpa [sub_sub_cancel] using infimalConv_le f (erealIndicator {a}) x (x - a)
  by_cases hy : x - y = a
  · simp [show y = x - a by rw [← hy, sub_sub_cancel]]
  · rw [erealIndicator_of_notMem (by simpa using hy), EReal.add_top_of_ne_bot (hf y)]; exact le_top

/-- Left convolution of `erealIndicator {a}` with `f` (never `⊥`) translates `f` by `a`. -/
theorem erealIndicator_singleton_infimalConv {f : E → EReal} (hf : ∀ y, f y ≠ ⊥) (a x : E) :
    infimalConv (erealIndicator {a}) f x = f (x - a) :=
  (infimalConv_comm_apply _ _ x).trans (infimalConv_erealIndicator_singleton hf a x)

/-- **Right unit law**: `infimalConv f (erealIndicator {0}) = f` when `∀ y, f y ≠ ⊥`. -/
theorem infimalConv_erealIndicator_zero {f : E → EReal} (hf : ∀ y, f y ≠ ⊥) :
    infimalConv f (erealIndicator {0}) = f :=
  funext fun x ↦ by rw [infimalConv_erealIndicator_singleton hf, sub_zero]

/-- **Left unit law**: `infimalConv (erealIndicator {0}) f = f` when `∀ y, f y ≠ ⊥`. -/
theorem erealIndicator_zero_infimalConv {f : E → EReal} (hf : ∀ y, f y ≠ ⊥) :
    infimalConv (erealIndicator {0}) f = f :=
  (infimalConv_comm _ _).trans (infimalConv_erealIndicator_zero hf)

/-- `infimalConv f (erealIndicator {a})` is exact at every `x` via `x - a` when `∀ y, f y ≠ ⊥`. -/
theorem isExactInfimalConvAt_erealIndicator_singleton {f : E → EReal}
    (hf : ∀ y, f y ≠ ⊥) (a x : E) :
    IsExactInfimalConvAt f (erealIndicator {a}) x (x - a) := by
  rw [isExactInfimalConvAt_iff, infimalConv_erealIndicator_singleton hf, sub_sub_cancel,
    erealIndicator_of_mem (mem_singleton a), add_zero]

/-- **Associativity of infimal convolution** under non-`⊥` of `infimalConv f g` and
`infimalConv g h` (which automatically forces `f`, `g`, `h` to avoid `⊥`). -/
theorem infimalConv_assoc {f g h : E → EReal}
    (hfg : ∀ z, infimalConv f g z ≠ ⊥) (hgh : ∀ z, infimalConv g h z ≠ ⊥) :
    infimalConv (infimalConv f g) h = infimalConv f (infimalConv g h) := by
  have hf : ∀ y, f y ≠ ⊥ := ne_bot_left_of_infimalConv_ne_bot (hfg 0)
  have hh : ∀ y, h y ≠ ⊥ := ne_bot_right_of_infimalConv_ne_bot (hgh 0)
  ext x
  have lhs_eq : infimalConv (infimalConv f g) h x =
      ⨅ y, ⨅ w, (f y + g w + h (x - y - w)) := by
    rw [infimalConv_apply]
    have hstep (z : E) : infimalConv f g z + h (x - z) = ⨅ y, (f y + g (z - y) + h (x - z)) := by
      rw [infimalConv_apply f g z]
      exact iInf_add_of_ne_bot (by rw [← infimalConv_apply]; exact hfg z) (hh (x - z))
    simp_rw [hstep]; rw [iInf_comm]; refine iInf_congr fun y ↦ ?_
    rw [← (Equiv.addLeft y).iInf_comp]
    exact iInf_congr fun w ↦ by simp [sub_sub]
  have rhs_eq : infimalConv f (infimalConv g h) x =
      ⨅ y, ⨅ w, (f y + g w + h (x - y - w)) := by
    rw [infimalConv_apply]; refine iInf_congr fun y ↦ ?_
    rw [infimalConv_apply g h (x - y),
      add_iInf_of_ne_bot (hf y) (by rw [← infimalConv_apply]; exact hgh (x - y))]
    exact iInf_congr fun w ↦ (add_assoc (f y) (g w) (h (x - y - w))).symm
  rw [lhs_eq, rhs_eq]

/-- Real lower bounds on `f` and `g` ensure `infimalConv f g z ≠ ⊥` for every `z : E`. -/
theorem infimalConv_ne_bot_of_bddBelow {f g : E → EReal}
    (hf : ∃ c : ℝ, ∀ x, (c : EReal) ≤ f x) (hg : ∃ c : ℝ, ∀ x, (c : EReal) ≤ g x) (z : E) :
    infimalConv f g z ≠ ⊥ := by
  obtain ⟨c₁, hc₁⟩ := hf; obtain ⟨c₂, hc₂⟩ := hg
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (c₁ + c₂)) (le_infimalConv_iff.2 fun y ↦ ?_)
  rw [EReal.coe_add]; exact add_le_add (hc₁ y) (hc₂ (z - y))

/-- **Associativity of infimal convolution for functionals bounded below by real constants.** -/
theorem infimalConv_assoc_of_bddBelow {f g h : E → EReal}
    (hf : ∃ c : ℝ, ∀ x, (c : EReal) ≤ f x) (hg : ∃ c : ℝ, ∀ x, (c : EReal) ≤ g x)
    (hh : ∃ c : ℝ, ∀ x, (c : EReal) ≤ h x) :
    infimalConv (infimalConv f g) h = infimalConv f (infimalConv g h) :=
  infimalConv_assoc (infimalConv_ne_bot_of_bddBelow hf hg) (infimalConv_ne_bot_of_bddBelow hg hh)

/-- **Global infimum of an infimal convolution**: whenever `{⨅ f, ⨅ g} ≠ {⊥, ⊤}`,
`⨅ x, infimalConv f g x = (⨅ y, f y) + (⨅ z, g z)`. -/
theorem iInf_infimalConv {f g : E → EReal}
    (h₁ : (⨅ y, f y) ≠ ⊥ ∨ (⨅ z, g z) ≠ ⊤) (h₂ : (⨅ y, f y) ≠ ⊤ ∨ (⨅ z, g z) ≠ ⊥) :
    (⨅ x, infimalConv f g x) = (⨅ y, f y) + (⨅ z, g z) := by
  simp_rw [infimalConv_apply]; rw [iInf_comm]
  have hreindex (y : E) : (⨅ x, (f y + g (x - y))) = ⨅ z, (f y + g z) := by
    rw [← (Equiv.addRight y).iInf_comp]; simp
  simp_rw [hreindex]; exact iInf_add_iInf h₁ h₂

/-- Global infimum additivity for proper functionals `f` and `g`. -/
theorem iInf_infimalConv_of_isProper {f g : E → EReal} (hf : IsProper f) (hg : IsProper g) :
    (⨅ x, infimalConv f g x) = (⨅ y, f y) + (⨅ z, g z) := by
  obtain ⟨y₀, hy₀⟩ := hf.exists_ne_top; obtain ⟨z₀, hz₀⟩ := hg.exists_ne_top
  exact iInf_infimalConv (.inr (ne_top_of_le_ne_top hz₀ (iInf_le g z₀)))
    (.inl (ne_top_of_le_ne_top hy₀ (iInf_le f y₀)))

/-- Global infimum additivity when `f` and `g` are each bounded below by real constants. -/
theorem iInf_infimalConv_of_bddBelow {f g : E → EReal}
    (hf : ∃ c : ℝ, ∀ y, (c : EReal) ≤ f y) (hg : ∃ c : ℝ, ∀ z, (c : EReal) ≤ g z) :
    (⨅ x, infimalConv f g x) = (⨅ y, f y) + (⨅ z, g z) := by
  obtain ⟨c₁, hc₁⟩ := hf; obtain ⟨c₂, hc₂⟩ := hg
  exact iInf_infimalConv (.inl (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c₁) (le_iInf hc₁)))
    (.inr (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c₂) (le_iInf hc₂)))

/-- **Minkowski addition of strict real epigraphs**: when `f` and `g` never take `⊥`,
`strictEpigraph (infimalConv f g) = strictEpigraph f + strictEpigraph g`. -/
theorem strictEpigraph_infimalConv {f g : E → EReal}
    (hf : ∀ x, f x ≠ ⊥) (hg : ∀ x, g x ≠ ⊥) :
    strictEpigraph (infimalConv f g) = strictEpigraph f + strictEpigraph g := by
  ext ⟨x, r⟩
  rw [mem_strictEpigraph_iff, infimalConv_lt_iff, Set.mem_add]
  constructor
  · rintro ⟨y, hy⟩
    have hfy_top : f y ≠ ⊤ := fun htop ↦ not_top_lt (by
      rwa [htop, EReal.top_add_of_ne_bot (hg (x - y))] at hy)
    have hgy_top : g (x - y) ≠ ⊤ := fun htop ↦ not_top_lt (by
      rwa [htop, EReal.add_top_of_ne_bot (hf y)] at hy)
    set a := (f y).toReal; set b := (g (x - y)).toReal
    have hfa : f y = (a : EReal) := (EReal.coe_toReal hfy_top (hf y)).symm
    have hgb : g (x - y) = (b : EReal) := (EReal.coe_toReal hgy_top (hg (x - y))).symm
    rw [hfa, hgb, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
    set s := a + (r - (a + b)) / 2
    refine ⟨(y, s), ?_, (x - y, r - s), ?_, by ext <;> simp⟩
    · rw [mem_strictEpigraph_iff, hfa, EReal.coe_lt_coe_iff]; simp only [s]; linarith
    · rw [mem_strictEpigraph_iff, hgb, EReal.coe_lt_coe_iff]; simp only [s]; linarith
  · rintro ⟨⟨y, s⟩, hys, ⟨w, t⟩, hwt, hsum⟩
    rw [mem_strictEpigraph_iff] at hys hwt
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hsum
    obtain ⟨rfl, rfl⟩ := hsum
    exact ⟨y, by simpa only [add_sub_cancel_left, EReal.coe_add] using EReal.add_lt_add hys hwt⟩
end InfimalConvolutionGroup

/-! ### Convexity preservation under infimal convolution -/

section ConvexPreservation
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Convexity preservation of infimal convolution**: if `f, g : E → EReal` never take `⊥` and
both have convex real epigraphs in `E × ℝ`, then `infimalConv f g` also has convex real epigraph. -/
theorem convex_epigraph_infimalConv {f g : E → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) :
    Convex ℝ {p : E × ℝ | infimalConv f g p.1 ≤ p.2} := by
  rw [← convex_strictEpigraph_iff, strictEpigraph_infimalConv hf_bot hg_bot]
  exact (convex_strictEpigraph_iff.2 hf).add (convex_strictEpigraph_iff.2 hg)
end ConvexPreservation

/-! ### Legendre–Fenchel conjugate and subdifferential of infimal convolution -/

section FenchelConjugateMonoid
variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- If `f : E → EReal` is proper, `fenchelConjugate B f` never takes the value `⊥`. -/
theorem IsProper.fenchelConjugate_ne_bot (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    (hf : IsProper f) (y : F) : fenchelConjugate B f y ≠ ⊥ :=
  let ⟨_, hx₀⟩ := hf.exists_ne_top; TauCeti.fenchelConjugate_ne_bot B hx₀ y

/-- The Legendre–Fenchel conjugate of `erealIndicator {a}` is `y ↦ B a y`. -/
theorem fenchelConjugate_erealIndicator_singleton (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (a : E) (y : F) :
    fenchelConjugate B (erealIndicator {a}) y = (B a y : EReal) := by
  refine le_antisymm (fenchelConjugate_le B fun x ↦ ?_)
    (by simpa using sub_le_fenchelConjugate B (erealIndicator {a}) a y)
  by_cases hx : x = a
  · simp [hx]
  · rw [erealIndicator_of_notMem (by simpa using hx), EReal.sub_top]; exact bot_le

/-- The Legendre–Fenchel conjugate of `erealIndicator {0}` is identically `0`. -/
@[simp] theorem fenchelConjugate_erealIndicator_zero (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (y : F) :
    fenchelConjugate B (erealIndicator {0}) y = 0 := by
  simp [fenchelConjugate_erealIndicator_singleton]
end FenchelConjugateMonoid

section FenchelDuality
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- **Legendre–Fenchel conjugate of an infimal convolution** under pointwise non-`⊥` guards:
`fenchelConjugate B (infimalConv f g) y = fenchelConjugate B f y + fenchelConjugate B g y`. -/
theorem fenchelConjugate_infimalConv_of_ne_bot (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f g : E → EReal}
    (hf : ∀ x, f x ≠ ⊥) (hg : ∀ x, g x ≠ ⊥) (y : F) :
    fenchelConjugate B (infimalConv f g) y = fenchelConjugate B f y + fenchelConjugate B g y := by
  rw [fenchelConjugate_apply, fenchelConjugate_apply, fenchelConjugate_apply]
  have hterm (x : E) : (B x y : EReal) - infimalConv f g x =
      ⨆ z, (((B z y : EReal) - f z) + ((B (x - z) y : EReal) - g (x - z))) := by
    rw [infimalConv_apply, coe_sub_iInf]
    refine iSup_congr fun z ↦ ?_
    have hlin : B x y = B z y + B (x - z) y := by
      conv_lhs => rw [show x = z + (x - z) by abel]
      simp
    exact hlin ▸ coe_add_sub_add (hf z) (hg (x - z))
  simp_rw [hterm]; rw [iSup_comm]
  have hreindex (z : E) :
      (⨆ x, (((B z y : EReal) - f z) + ((B (x - z) y : EReal) - g (x - z)))) =
      ⨆ w, (((B z y : EReal) - f z) + ((B w y : EReal) - g w)) := by
    rw [← (Equiv.addRight z).iSup_comp]; simp
  simp_rw [hreindex]; exact iSup_add_iSup _ _

/-- **Legendre–Fenchel conjugate of an infimal convolution** for proper functionals `f` and `g`:
`fenchelConjugate B (infimalConv f g) y = fenchelConjugate B f y + fenchelConjugate B g y`. -/
theorem fenchelConjugate_infimalConv (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f g : E → EReal}
    (hf : IsProper f) (hg : IsProper g) (y : F) :
    fenchelConjugate B (infimalConv f g) y = fenchelConjugate B f y + fenchelConjugate B g y :=
  fenchelConjugate_infimalConv_of_ne_bot B hf.ne_bot hg.ne_bot y

/-- Combined non-`⊥` and additivity statement for the Legendre–Fenchel conjugate of the infimal
convolution of two proper functionals. -/
theorem fenchelConjugate_ne_bot_and_infimalConv (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f g : E → EReal}
    (hf : IsProper f) (hg : IsProper g) (y : F) :
    fenchelConjugate B f y ≠ ⊥ ∧ fenchelConjugate B g y ≠ ⊥ ∧
      fenchelConjugate B (infimalConv f g) y = fenchelConjugate B f y + fenchelConjugate B g y :=
  ⟨hf.fenchelConjugate_ne_bot B y, hg.fenchelConjugate_ne_bot B y,
    fenchelConjugate_infimalConv B hf hg y⟩

/-- **Subdifferential characterization at an exact infimal convolution decomposition.** Whenever
`f, g : E → EReal` never take `⊥` and `IsExactInfimalConvAt f g x z` holds,
`y ∈ subdifferential B (infimalConv f g) x ↔
  y ∈ subdifferential B f z ∧ y ∈ subdifferential B g (x - z)`. -/
theorem mem_subdifferential_infimalConv_iff (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f g : E → EReal} {x z : E}
    {y : F} (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ u, g u ≠ ⊥)
    (hexact : IsExactInfimalConvAt f g x z) :
    y ∈ subdifferential B (infimalConv f g) x ↔
      y ∈ subdifferential B f z ∧ y ∈ subdifferential B g (x - z) := by
  rcases eq_or_ne (f z) ⊤ with hfz | hfz
  · have htop : infimalConv f g x = ⊤ := by
      rw [isExactInfimalConvAt_iff.1 hexact, hfz, EReal.top_add_of_ne_bot (hg_bot (x - z))]
    simp [subdifferential_eq_empty_of_eq_top B htop, subdifferential_eq_empty_of_eq_top B hfz]
  rcases eq_or_ne (g (x - z)) ⊤ with hgz | hgz
  · have htop : infimalConv f g x = ⊤ := by
      rw [isExactInfimalConvAt_iff.1 hexact, hgz, EReal.add_top_of_ne_bot (hf_bot z)]
    simp [subdifferential_eq_empty_of_eq_top B htop, subdifferential_eq_empty_of_eq_top B hgz]
  rw [mem_subdifferential_iff_add_fenchelConjugate_eq, isExactInfimalConvAt_iff.1 hexact,
    fenchelConjugate_infimalConv_of_ne_bot B hf_bot hg_bot y, add_add_add_comm,
    mem_subdifferential_iff_add_fenchelConjugate_eq,
    mem_subdifferential_iff_add_fenchelConjugate_eq]
  rw [show B x y = B z y + B (x - z) y by (conv_lhs => rw [show x = z + (x - z) by abel]); simp]
  exact add_eq_coe_add_iff_of_le
    (le_add_fenchelConjugate B (hf_bot z) (fenchelConjugate_ne_bot B hfz y))
    (le_add_fenchelConjugate B (hg_bot (x - z)) (fenchelConjugate_ne_bot B hgz y))

/-- **Subdifferential intersection formula at an exact infimal convolution decomposition.** When
`f, g : E → EReal` never take `⊥` and `IsExactInfimalConvAt f g x z` holds,
`subdifferential B (infimalConv f g) x = subdifferential B f z ∩ subdifferential B g (x - z)`. -/
theorem subdifferential_infimalConv_eq_inter (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f g : E → EReal} {x z : E}
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ u, g u ≠ ⊥)
    (hexact : IsExactInfimalConvAt f g x z) :
    subdifferential B (infimalConv f g) x =
      subdifferential B f z ∩ subdifferential B g (x - z) :=
  Set.ext fun _ ↦ mem_subdifferential_infimalConv_iff B hf_bot hg_bot hexact
end FenchelDuality

/-! ### Bridge to Moreau–Yosida approximation and Hilbert proximal operators -/

section MoreauYosidaSeminormed
variable {E : Type*} [SeminormedAddCommGroup E]

/-- On a seminormed additive commutative group `E`, for `0 < τ`, `moreauYosida φ τ` coincides with
the infimal convolution of `φ` and `z ↦ ((‖z‖ ^ 2 / (2 * τ) : ℝ) : EReal)`. -/
theorem moreauYosida_eq_infimalConv (φ : E → EReal) {τ : ℝ≥0} (hτ : 0 < τ) (x : E) :
    moreauYosida φ τ x = infimalConv φ (fun z ↦ ((‖z‖ ^ 2 / (2 * τ) : ℝ) : EReal)) x := by
  rw [moreauYosida_eq_iInf, infimalConv_apply]
  exact iInf_congr fun y ↦ by rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm]

/-- For `0 < τ`, `y ∈ moreauYosidaResolvent φ τ x` iff the quadratic infimal convolution is exact
at `x` via `y`. -/
theorem mem_moreauYosidaResolvent_iff_isExactInfimalConvAt (φ : E → EReal) {τ : ℝ≥0}
    (hτ : 0 < τ) (x y : E) :
    y ∈ moreauYosidaResolvent φ τ x ↔
      IsExactInfimalConvAt φ (fun z ↦ ((‖z‖ ^ 2 / (2 * τ) : ℝ) : EReal)) x y := by
  rw [mem_moreauYosidaResolvent_iff_eq_moreauYosida, isExactInfimalConvAt_iff,
    moreauYosida_eq_infimalConv φ hτ x, coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm]
  simp [edist_ne_top x y, eq_comm]
end MoreauYosidaSeminormed

section MoreauYosidaNormed
variable {H : Type*} [NormedAddCommGroup H]

/-- For `0 < τ`, `moreauEnvelope φ τ x` is the `toReal` of the quadratic infimal convolution. -/
theorem moreauEnvelope_eq_toReal_infimalConv (φ : H → EReal) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    moreauEnvelope φ τ x =
      (infimalConv φ (fun z ↦ ((‖z‖ ^ 2 / (2 * τ) : ℝ) : EReal)) x).toReal := by
  rw [moreauEnvelope_def, moreauYosida_eq_infimalConv φ hτ x]
end MoreauYosidaNormed

section MoreauYosidaHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal} {τ : ℝ≥0}

/-- On a Hilbert space `H`, for proper lower semicontinuous `φ` with convex real epigraph and
`0 < τ`, the quadratic infimal convolution at `x` is exact via `proximalMap φ τ x`. -/
theorem isExactInfimalConvAt_proximalMap (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (x : H) :
    IsExactInfimalConvAt φ (fun z ↦ ((‖z‖ ^ 2 / (2 * τ) : ℝ) : EReal)) x (proximalMap φ τ x) :=
  (mem_moreauYosidaResolvent_iff_isExactInfimalConvAt φ hτ x (proximalMap φ τ x)).1
    (proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hτ x)

/-- On a Hilbert space `H`, for proper lower semicontinuous `φ` with convex real epigraph and
`0 < τ`, the quadratic infimal convolution is exact at every `x : H`. -/
theorem isExactInfimalConv_of_hilbert (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (x : H) :
    IsExactInfimalConv φ (fun z ↦ ((‖z‖ ^ 2 / (2 * τ) : ℝ) : EReal)) x :=
  (isExactInfimalConvAt_proximalMap hφ hconv hlsc hτ x).isExactInfimalConv
end MoreauYosidaHilbert

/-! ### Non-vacuity and non-tautology witnesses -/

section VectorSpaceWitnesses
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Positive exactness and witness-sensitivity on any nontrivial real vector space `E`: there exist
proper functionals `f, g : E → EReal` with convex real epigraphs and `x, z, w : E` (`z ≠ w`) with
`infimalConv f g x = 0`, `IsExactInfimalConvAt f g x z`, and `¬ IsExactInfimalConvAt f g x w`. -/
theorem exists_isExactInfimalConv_and_not_at [Nontrivial E] :
    ∃ (f g : E → EReal) (x z w : E),
      IsProper f ∧ IsProper g ∧
        Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} ∧ Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} ∧
        z ≠ w ∧ infimalConv f g x = 0 ∧ IsExactInfimalConvAt f g x z ∧
        IsExactInfimalConv f g x ∧ ¬ IsExactInfimalConvAt f g x w := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hex : IsExactInfimalConvAt (erealIndicator {v}) (erealIndicator {v}) (v + v) v := by
    simpa only [add_sub_cancel_right] using
      isExactInfimalConvAt_erealIndicator_singleton (erealIndicator_ne_bot {v}) v (v + v)
  refine ⟨erealIndicator {v}, erealIndicator {v}, v + v, v, 0,
    isProper_erealIndicator_iff.2 (singleton_nonempty v),
    isProper_erealIndicator_iff.2 (singleton_nonempty v),
    convex_epigraph_erealIndicator_iff.2 (convex_singleton v),
    convex_epigraph_erealIndicator_iff.2 (convex_singleton v),
    hv, ?_, hex, hex.isExactInfimalConv, ?_⟩
  · rw [infimalConv_erealIndicator_singleton (erealIndicator_ne_bot {v}), add_sub_cancel_right,
      erealIndicator_of_mem (mem_singleton v)]
  · rw [isExactInfimalConvAt_iff,
      infimalConv_erealIndicator_singleton (erealIndicator_ne_bot {v}), add_sub_cancel_right,
      erealIndicator_of_mem (mem_singleton v), sub_zero]
    rw [erealIndicator_of_notMem (by simpa using hv.symm),
      EReal.top_add_of_ne_bot (erealIndicator_ne_bot {v} _)]
    exact EReal.zero_ne_top

/-- **Non-exactness witness on any nontrivial real vector space `E`**: there exist proper
functionals `f, g : E → EReal` with convex real epigraphs and `x : E` such that
`infimalConv f g x = 0` (finite!), yet `¬ IsExactInfimalConv f g x`. -/
theorem exists_isProper_convex_not_isExactInfimalConv [Nontrivial E] :
    ∃ (f g : E → EReal) (x : E),
      IsProper f ∧ IsProper g ∧
        Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} ∧ Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} ∧
        infimalConv f g x = 0 ∧ ¬ IsExactInfimalConv f g x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hinj : Function.Injective (fun t : ℝ ↦ t • v) := fun t₁ t₂ h ↦ by
    dsimp only at h
    exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, h, sub_self])).resolve_right hv)
  let P (y : E) : Prop := ∃ t : ℝ, 0 < t ∧ t • v = y
  let f : E → EReal := fun y ↦ by classical exact if h : P y then (h.choose : EReal) else ⊤
  have hf_ray {t : ℝ} (ht : 0 < t) : f (t • v) = (t : EReal) := by
    have hp : P (t • v) := ⟨t, ht, rfl⟩
    have hdite : f (t • v) = (hp.choose : EReal) := by simp only [f, hp, ↓reduceDIte]
    rw [hdite, hinj hp.choose_spec.2]
  have hf_not {y : E} (hy : ¬ P y) : f y = ⊤ := by simp only [f, hy, ↓reduceDIte]
  have hf_bot (y : E) : f y ≠ ⊥ := by by_cases hy : P y <;> simp [f, hy]
  have hf_pos (y : E) : (0 : EReal) < f y := by
    by_cases hy : P y
    · obtain ⟨t, ht, rfl⟩ := hy; rwa [hf_ray ht, EReal.coe_pos]
    · rw [hf_not hy]; exact EReal.zero_lt_top
  have hf_prop : IsProper f :=
    isProper_iff.2 ⟨hf_bot, (1 : ℝ) • v, by rw [hf_ray zero_lt_one]; exact EReal.coe_ne_top 1⟩
  have hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq] at hp₁ hp₂ ⊢
    have hp₁' : P p₁.1 := by
      by_contra hnot; exact EReal.coe_ne_top p₁.2 (top_le_iff.1 (hf_not hnot ▸ hp₁))
    have hp₂' : P p₂.1 := by
      by_contra hnot; exact EReal.coe_ne_top p₂.2 (top_le_iff.1 (hf_not hnot ▸ hp₂))
    obtain ⟨t₁, ht₁, hx₁⟩ := hp₁'; obtain ⟨t₂, ht₂, hx₂⟩ := hp₂'
    rw [← hx₁, hf_ray ht₁, EReal.coe_le_coe_iff] at hp₁
    rw [← hx₂, hf_ray ht₂, EReal.coe_le_coe_iff] at hp₂
    have ht_comb : 0 < a * t₁ + b * t₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith [mul_nonneg hb ht₂.le]
    have hx_comb : (a * t₁ + b * t₂) • v = (a • p₁ + b • p₂).1 := by
      simp only [Prod.fst_add, Prod.smul_fst, ← hx₁, ← hx₂, add_smul, mul_smul]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← hx_comb, hf_ray ht_comb,
      EReal.coe_le_coe_iff]
    nlinarith
  let g : E → EReal := erealIndicator univ
  have hinf0 : infimalConv f g 0 = 0 := by
    refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun ε hε ↦ ?_)
      (le_infimalConv_iff.2 fun y ↦ ?_)
    · rw [EReal.coe_pos] at hε
      have hle := infimalConv_le f g 0 ((ε / 2) • v)
      simp only [g, erealIndicator_of_mem (mem_univ _), add_zero, hf_ray (half_pos hε)] at hle
      exact hle.trans (EReal.coe_le_coe_iff.2 (by linarith))
    · simp only [g, erealIndicator_of_mem (mem_univ _), add_zero]; exact (hf_pos y).le
  refine ⟨f, g, 0, hf_prop, isProper_erealIndicator_iff.2 univ_nonempty, hf_conv,
    convex_epigraph_erealIndicator_iff.2 convex_univ, hinf0, ?_⟩
  rw [isExactInfimalConv_iff]; push Not; intro z; rw [hinf0]
  simp only [g, erealIndicator_of_mem (mem_univ _), add_zero]; exact (hf_pos z).ne
end VectorSpaceWitnesses

section HilbertWitnesses
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Active witness on any nontrivial Hilbert space `H`: for `f = (y ↦ ‖y‖ ^ 2 / 2)` and nonzero
`x : H`, `z = (2⁻¹ : ℝ) • x` (`z ≠ 0`, `z ≠ x`) satisfies `IsExactInfimalConvAt f f x z` and
`z ∈ subdifferential (innerₗ H) (infimalConv f f) x`. -/
theorem exists_hilbert_infimalConv_exact_subdifferential [Nontrivial H] :
    ∃ (f : H → EReal) (x z : H),
      IsProper f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f ∧
        x ≠ 0 ∧ z ≠ 0 ∧ z ≠ x ∧ IsExactInfimalConvAt f f x z ∧
        z ∈ subdifferential (innerₗ H) (infimalConv f f) x ∧
        subdifferential (innerₗ H) (infimalConv f f) x =
          subdifferential (innerₗ H) f z ∩ subdifferential (innerₗ H) f (x - z) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let f : H → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
  have hf_eq : (fun z : H ↦ ((‖z‖ ^ 2 / (2 * (1 : ℝ≥0)) : ℝ) : EReal)) = f := by ext y; simp [f]
  set z := (2⁻¹ : ℝ) • x
  have hz_prox : proximalMap f 1 x = z := by
    simp only [f, z]; rw [proximalMap_half_norm_sq]; norm_num
  have hexact : IsExactInfimalConvAt f f x z := by
    have h := isExactInfimalConvAt_proximalMap isProper_half_norm_sq convex_epigraph_half_norm_sq
      lowerSemicontinuous_half_norm_sq (τ := 1) zero_lt_one x
    rwa [hf_eq, hz_prox] at h
  have hz0 : z ≠ 0 := smul_ne_zero (by norm_num) hx
  have hzx : z ≠ x := fun h ↦ hx <| by
    have h' : ((2⁻¹ : ℝ) - 1) • x = 0 := by
      calc ((2⁻¹ : ℝ) - 1) • x = z - x := by simp only [z, sub_smul, one_smul]
        _ = 0 := sub_eq_zero.2 h
    exact (smul_eq_zero.1 h').resolve_left (by norm_num)
  have hxz_eq : x - z = z := by
    calc x - z = (1 - (2⁻¹ : ℝ)) • x := by simp only [z, sub_smul, one_smul]
      _ = z := by simp only [z]; norm_num
  have hz_sub : z ∈ subdifferential (innerₗ H) f z := by
    have h := smul_sub_proximalMap_mem_subdifferential isProper_half_norm_sq
      convex_epigraph_half_norm_sq lowerSemicontinuous_half_norm_sq (τ := 1) zero_lt_one x
    simpa [f, hz_prox, hxz_eq] using h
  have hinter := subdifferential_infimalConv_eq_inter (innerₗ H) isProper_half_norm_sq.ne_bot
    isProper_half_norm_sq.ne_bot hexact
  refine ⟨f, x, z, isProper_half_norm_sq, convex_epigraph_half_norm_sq,
    lowerSemicontinuous_half_norm_sq, hx, hz0, hzx, hexact, ?_, hinter⟩
  rw [hinter, hxz_eq, inter_self]; exact hz_sub
end HilbertWitnesses

end TauCeti

end

end
