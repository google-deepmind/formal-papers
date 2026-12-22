module

public import PaperLib.Combinatorics.Additive.ConvexFinset

import PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber
import Mathlib.Analysis.Convex.Continuous

/-!
# Convex-Curve Translate Incidences and the Elekes–Nathanson–Ruzsa Theorem

Develops the planar point–curve incidence theory for translates
$\ell_{a, b} = \{(x, y) \in \mathbb{R}^2 : y = f(x + a) - b\}$ of globally strictly convex
functions $f : \mathbb{R} \to \mathbb{R}$ (`StrictConvexOn ℝ Set.univ f`) in Lean with standard
axioms. Via Székely's topological Crossing Lemma method on consecutive graph-arc drawings in `ℂ`,
we prove the Szemerédi–Trotter incidence bound for translates of strictly convex curves and deduce
the Elekes–Nathanson–Ruzsa (1999/2000) lower bounds on $|A + B|$, $|A - B|$, $|A + A|$, and
$|A - A|$ for additively convex finite sets $A \subseteq \mathbb{R}$.

## Main declarations

- **Convex translate curves and strict-convexity rigidity (`namespace Real`)**:
  `Real.convexTranslateCurve`, `Real.convexTranslateCurve_def`,
  `Real.mem_convexTranslateCurve_iff`, `Real.continuous_of_strictConvexOn`,
  `Real.strictMono_sub_of_strictConvexOn`, `Real.eq_of_mem_convexTranslateCurve`,
  `Real.convexTranslateCurve_injective`.
- **Set-incidence and convex-translate incidence APIs (`namespace Finset`)**:
  `Finset.setIncidences`, `Finset.setIncidences_def`, `Finset.setIncidences_empty_left`,
  `Finset.setIncidences_empty_right`, `Finset.setIncidences_singleton_left`,
  `Finset.setIncidences_singleton_right`, `Finset.setIncidences_eq_sum_sets`,
  `Finset.setIncidences_eq_sum_points`, `Finset.setIncidences_mono`,
  `Finset.setIncidences_union_left_le`, `Finset.setIncidences_union_right_le`,
  `Finset.setIncidences_le_card_mul_card`, `Finset.convexTranslateIncidences`,
  `Finset.convexTranslateIncidences_def`, `Finset.convexTranslateIncidences_empty_left`,
  `Finset.convexTranslateIncidences_empty_right`, `Finset.convexTranslateIncidences_eq_sum_params`,
  `Finset.convexTranslateIncidences_eq_sum_points`, `Finset.convexTranslateIncidences_mono`,
  `Finset.convexTranslateIncidences_le_card_mul_card`,
  `Finset.convexTranslateIncidences_eq_setIncidences_image`.
- **Szemerédi–Trotter bounds for convex curve translates (`namespace Finset`)**:
  `Finset.setIncidences_le_szemerediTrotter_of_strictConvexOn`,
  `Finset.convexTranslateIncidences_le_szemerediTrotter`.
- **Elekes–Nathanson–Ruzsa convex sumset and difference-set bounds (`namespace Finset`)**:
  `Finset.IsAddConvex.mul_rpow_half_le_card_add`,
  `Finset.IsAddConvex.mul_rpow_half_le_card_sub`,
  `Finset.IsAddConvex.mul_rpow_three_halves_le_card_sub`,
  `Finset.IsAddConvex.mul_rpow_three_halves_le_card_add`.
- **Non-vacuity and strict-convexity sharpness witnesses (`namespace Finset`)**:
  `Finset.exists_convexTranslateIncidences_witness`,
  `Finset.exists_convexOn_counterexample_without_strictConvexOn`.
-/

@[expose] public section

/-! ### 1. Convex-Curve Translates and Strict-Convexity Rigidity -/

namespace Real

/-- The translated planar curve $\ell_{a, b} = \{(x, y) \in \mathbb{R}^2 : y = f(x + a) - b\}$
associated to `f : ℝ → ℝ` and translation parameter `u = (a, b) : ℝ × ℝ`. -/
def convexTranslateCurve (f : ℝ → ℝ) (u : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 = f (p.1 + u.1) - u.2}

/-- Definitional expansion of `Real.convexTranslateCurve`. -/
theorem convexTranslateCurve_def (f : ℝ → ℝ) (u : ℝ × ℝ) :
    convexTranslateCurve f u = {p : ℝ × ℝ | p.2 = f (p.1 + u.1) - u.2} := rfl

@[simp, grind =]
theorem mem_convexTranslateCurve_iff {f : ℝ → ℝ} {u p : ℝ × ℝ} :
    p ∈ convexTranslateCurve f u ↔ p.2 = f (p.1 + u.1) - u.2 := Iff.rfl

/-- Every globally strictly convex function `f : ℝ → ℝ` is continuous on `ℝ`. -/
theorem continuous_of_strictConvexOn {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f) :
    Continuous f :=
  continuousOn_univ.mp (hf.convexOn.continuousOn isOpen_univ)

/-- For a globally strictly convex function `f : ℝ → ℝ` and positive shift `h > 0`, the forward
difference `x ↦ f (x + h) - f x` is strictly increasing on `ℝ`. -/
theorem strictMono_sub_of_strictConvexOn {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {h : ℝ} (hh : 0 < h) : StrictMono (fun x ↦ f (x + h) - f x) := by
  intro x y hxy
  set D : ℝ := y + h - x
  have hD : 0 < D := by dsimp [D]; linarith
  set s : ℝ := h / D
  set t : ℝ := (y - x) / D
  have hs : 0 < s := div_pos hh hD
  have ht : 0 < t := div_pos (sub_pos.mpr hxy) hD
  have hts : t + s = 1 := by
    dsimp [s, t]; rw [← add_div, show y - x + h = D by dsimp [D]; ring, div_self hD.ne']
  have hst : s + t = 1 := by linarith
  have hne : x ≠ y + h := by linarith
  have hc1 : t • x + s • (y + h) = x + h := by
    simp only [smul_eq_mul, s, t]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD.ne']
    dsimp [D]; ring
  have hc2 : s • x + t • (y + h) = y := by
    simp only [smul_eq_mul, s, t]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD.ne']
    dsimp [D]; ring
  have hi1 := hf.2 trivial trivial hne ht hs hts
  have hi2 := hf.2 trivial trivial hne hs ht hst
  rw [hc1] at hi1; rw [hc2] at hi2
  simp only [smul_eq_mul] at hi1 hi2
  have hsum : f (x + h) + f y < (t + s) * f x + (s + t) * f (y + h) := by linarith
  rw [hts, hst, one_mul, one_mul] at hsum
  linarith

private lemma eq_of_mem_convexTranslateCurve_of_lt {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) {u₁ u₂ p q : ℝ × ℝ} (hlt : u₁.1 < u₂.1)
    (hp₁ : p ∈ convexTranslateCurve f u₁) (hq₁ : q ∈ convexTranslateCurve f u₁)
    (hp₂ : p ∈ convexTranslateCurve f u₂) (hq₂ : q ∈ convexTranslateCurve f u₂) :
    p = q := by
  rw [mem_convexTranslateCurve_iff] at hp₁ hq₁ hp₂ hq₂
  set h : ℝ := u₂.1 - u₁.1
  have hinj := (strictMono_sub_of_strictConvexOn hf (sub_pos.mpr hlt)).injective
  have heval : f ((p.1 + u₁.1) + h) - f (p.1 + u₁.1) =
      f ((q.1 + u₁.1) + h) - f (q.1 + u₁.1) := by
    rw [show (p.1 + u₁.1) + h = p.1 + u₂.1 by dsimp [h]; ring,
      show (q.1 + u₁.1) + h = q.1 + u₂.1 by dsimp [h]; ring]
    linarith
  have hx : p.1 = q.1 := by linarith [hinj heval]
  exact Prod.ext hx (by rw [hp₁, hq₁, hx])

/-- Two distinct translates `convexTranslateCurve f u₁` and `convexTranslateCurve f u₂`
(`u₁ ≠ u₂`) of a globally strictly convex function `f` intersect in at most one point. -/
theorem eq_of_mem_convexTranslateCurve {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {u₁ u₂ p q : ℝ × ℝ} (hu : u₁ ≠ u₂)
    (hp₁ : p ∈ convexTranslateCurve f u₁) (hq₁ : q ∈ convexTranslateCurve f u₁)
    (hp₂ : p ∈ convexTranslateCurve f u₂) (hq₂ : q ∈ convexTranslateCurve f u₂) :
    p = q := by
  rcases lt_trichotomy u₁.1 u₂.1 with hlt | heq | hgt
  · exact eq_of_mem_convexTranslateCurve_of_lt hf hlt hp₁ hq₁ hp₂ hq₂
  · exfalso
    rw [mem_convexTranslateCurve_iff] at hp₁ hp₂
    exact hu (Prod.ext heq (by rw [heq] at hp₁; linarith))
  · exact eq_of_mem_convexTranslateCurve_of_lt hf hgt hp₂ hq₂ hp₁ hq₁

/-- For a globally strictly convex function `f : ℝ → ℝ`, distinct parameters `u ∈ ℝ × ℝ` define
distinct curves `convexTranslateCurve f u`. -/
theorem convexTranslateCurve_injective {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f) :
    Function.Injective (convexTranslateCurve f) := by
  intro u₁ u₂ heq
  by_contra hu
  let p : ℝ × ℝ := (0, f (0 + u₁.1) - u₁.2)
  let q : ℝ × ℝ := (1, f (1 + u₁.1) - u₁.2)
  have hp₁ : p ∈ convexTranslateCurve f u₁ := rfl
  have hq₁ : q ∈ convexTranslateCurve f u₁ := rfl
  have hpq := eq_of_mem_convexTranslateCurve hf hu hp₁ hq₁ (heq ▸ hp₁) (heq ▸ hq₁)
  have h01 : (0 : ℝ) = 1 := congrArg Prod.fst hpq
  norm_num at h01

end Real

/-! ### 2. Set-Incidence and Convex-Translate Incidence Counting APIs -/

namespace Finset

section IncidenceAPI

/-- Number of incidences between a finite point set `P : Finset α` and a finite family of subsets
`L : Finset (Set α)`, counting `{(p, ℓ) ∈ P ×ˢ L | p ∈ ℓ}`. -/
noncomputable def setIncidences {α : Type*} (P : Finset α) (L : Finset (Set α)) : ℕ := by
  classical exact ((P ×ˢ L).filter fun pℓ ↦ pℓ.1 ∈ pℓ.2).card

/-- Definitional expansion of `Finset.setIncidences`. -/
theorem setIncidences_def {α : Type*} [DecidablePred fun pℓ : α × Set α ↦ pℓ.1 ∈ pℓ.2]
    (P : Finset α) (L : Finset (Set α)) :
    setIncidences P L = ((P ×ˢ L).filter fun pℓ ↦ pℓ.1 ∈ pℓ.2).card := by
  unfold setIncidences; congr 1; ext pℓ; simp

@[simp, grind =]
theorem setIncidences_empty_left {α : Type*} (L : Finset (Set α)) :
    setIncidences (∅ : Finset α) L = 0 := by
  classical simp [setIncidences_def]

@[simp, grind =]
theorem setIncidences_empty_right {α : Type*} (P : Finset α) :
    setIncidences P (∅ : Finset (Set α)) = 0 := by
  classical simp [setIncidences_def]

/-- Fiber-sum expansion of `Finset.setIncidences` summing over sets `ℓ ∈ L`. -/
theorem setIncidences_eq_sum_sets {α : Type*} (P : Finset α) (L : Finset (Set α))
    [∀ ℓ : Set α, DecidablePred fun p : α ↦ p ∈ ℓ] :
    setIncidences P L = ∑ ℓ ∈ L, (P.filter fun p ↦ p ∈ ℓ).card := by
  classical
  rw [setIncidences_def, Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Finset.card_filter]

/-- Fiber-sum expansion of `Finset.setIncidences` summing over points `p ∈ P`. -/
theorem setIncidences_eq_sum_points {α : Type*} (P : Finset α) (L : Finset (Set α))
    [∀ p : α, DecidablePred fun ℓ : Set α ↦ p ∈ ℓ] :
    setIncidences P L = ∑ p ∈ P, (L.filter fun ℓ ↦ p ∈ ℓ).card := by
  classical
  rw [setIncidences_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_filter]

@[simp, grind =]
theorem setIncidences_singleton_left {α : Type*} (p : α) (L : Finset (Set α))
    [DecidablePred fun ℓ : Set α ↦ p ∈ ℓ] :
    setIncidences {p} L = (L.filter fun ℓ ↦ p ∈ ℓ).card := by
  classical rw [setIncidences_eq_sum_points, Finset.sum_singleton]; congr 1; ext ℓ; simp

@[simp, grind =]
theorem setIncidences_singleton_right {α : Type*} (P : Finset α) (ℓ : Set α)
    [DecidablePred fun p : α ↦ p ∈ ℓ] :
    setIncidences P {ℓ} = (P.filter fun p ↦ p ∈ ℓ).card := by
  classical rw [setIncidences_eq_sum_sets, Finset.sum_singleton]; congr 1; ext p; simp

/-- Monotonicity of `Finset.setIncidences` in both arguments. -/
theorem setIncidences_mono {α : Type*} {P₁ P₂ : Finset α} {L₁ L₂ : Finset (Set α)}
    (hP : P₁ ⊆ P₂) (hL : L₁ ⊆ L₂) :
    setIncidences P₁ L₁ ≤ setIncidences P₂ L₂ := by
  classical
  rw [setIncidences_def, setIncidences_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hP hL))

/-- Subadditivity of `Finset.setIncidences` under finite unions of point sets. -/
theorem setIncidences_union_left_le {α : Type*} [DecidableEq α] (P₁ P₂ : Finset α)
    (L : Finset (Set α)) :
    setIncidences (P₁ ∪ P₂) L ≤ setIncidences P₁ L + setIncidences P₂ L := by
  classical
  rw [setIncidences_eq_sum_sets, setIncidences_eq_sum_sets,
    setIncidences_eq_sum_sets, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ℓ _ ↦ by rw [Finset.filter_union]; exact Finset.card_union_le _ _

/-- Subadditivity of `Finset.setIncidences` under finite unions of set families. -/
theorem setIncidences_union_right_le {α : Type*} [DecidableEq (Set α)] (P : Finset α)
    (L₁ L₂ : Finset (Set α)) :
    setIncidences P (L₁ ∪ L₂) ≤ setIncidences P L₁ + setIncidences P L₂ := by
  classical
  rw [setIncidences_eq_sum_points, setIncidences_eq_sum_points,
    setIncidences_eq_sum_points, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦ by rw [Finset.filter_union]; exact Finset.card_union_le _ _

/-- Trivial product upper bound $I(P, L) \le |P| |L|$ for `Finset.setIncidences`. -/
theorem setIncidences_le_card_mul_card {α : Type*} (P : Finset α) (L : Finset (Set α)) :
    setIncidences P L ≤ P.card * L.card := by
  classical rw [setIncidences_def, ← Finset.card_product]; exact Finset.card_filter_le _ _

/-- Number of incidences between a finite planar point set `P : Finset (ℝ × ℝ)` and the family of
translated curves `Real.convexTranslateCurve f u` indexed by `u ∈ T : Finset (ℝ × ℝ)`. -/
noncomputable def convexTranslateIncidences (f : ℝ → ℝ) (P T : Finset (ℝ × ℝ)) : ℕ := by
  classical exact ((P ×ˢ T).filter fun pu ↦ pu.1 ∈ Real.convexTranslateCurve f pu.2).card

/-- Definitional expansion of `Finset.convexTranslateIncidences`. -/
theorem convexTranslateIncidences_def (f : ℝ → ℝ)
    [DecidablePred fun pu : (ℝ × ℝ) × (ℝ × ℝ) ↦ pu.1 ∈ Real.convexTranslateCurve f pu.2]
    (P T : Finset (ℝ × ℝ)) :
    convexTranslateIncidences f P T =
      ((P ×ˢ T).filter fun pu ↦ pu.1 ∈ Real.convexTranslateCurve f pu.2).card := by
  unfold convexTranslateIncidences; congr 1; ext pu; simp

@[simp, grind =]
theorem convexTranslateIncidences_empty_left (f : ℝ → ℝ) (T : Finset (ℝ × ℝ)) :
    convexTranslateIncidences f ∅ T = 0 := by
  classical simp [convexTranslateIncidences_def]

@[simp, grind =]
theorem convexTranslateIncidences_empty_right (f : ℝ → ℝ) (P : Finset (ℝ × ℝ)) :
    convexTranslateIncidences f P ∅ = 0 := by
  classical simp [convexTranslateIncidences_def]

/-- Fiber-sum expansion of `Finset.convexTranslateIncidences` summing over parameters `u ∈ T`. -/
theorem convexTranslateIncidences_eq_sum_params (f : ℝ → ℝ) (P T : Finset (ℝ × ℝ))
    [∀ u : ℝ × ℝ, DecidablePred fun p : ℝ × ℝ ↦ p ∈ Real.convexTranslateCurve f u] :
    convexTranslateIncidences f P T =
      ∑ u ∈ T, (P.filter fun p ↦ p ∈ Real.convexTranslateCurve f u).card := by
  classical
  rw [convexTranslateIncidences_def, Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.card_filter]

/-- Fiber-sum expansion of `Finset.convexTranslateIncidences` summing over points `p ∈ P`. -/
theorem convexTranslateIncidences_eq_sum_points (f : ℝ → ℝ) (P T : Finset (ℝ × ℝ))
    [∀ p : ℝ × ℝ, DecidablePred fun u : ℝ × ℝ ↦ p ∈ Real.convexTranslateCurve f u] :
    convexTranslateIncidences f P T =
      ∑ p ∈ P, (T.filter fun u ↦ p ∈ Real.convexTranslateCurve f u).card := by
  classical
  rw [convexTranslateIncidences_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_filter]

/-- Monotonicity of `Finset.convexTranslateIncidences` in both `P` and `T`. -/
theorem convexTranslateIncidences_mono (f : ℝ → ℝ) {P₁ P₂ T₁ T₂ : Finset (ℝ × ℝ)}
    (hP : P₁ ⊆ P₂) (hT : T₁ ⊆ T₂) :
    convexTranslateIncidences f P₁ T₁ ≤ convexTranslateIncidences f P₂ T₂ := by
  classical
  rw [convexTranslateIncidences_def, convexTranslateIncidences_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hP hT))

/-- Trivial product upper bound $I_f(P, T) \le |P| |T|$ for `Finset.convexTranslateIncidences`. -/
theorem convexTranslateIncidences_le_card_mul_card (f : ℝ → ℝ) (P T : Finset (ℝ × ℝ)) :
    convexTranslateIncidences f P T ≤ P.card * T.card := by
  classical
  rw [convexTranslateIncidences_def, ← Finset.card_product]
  exact Finset.card_filter_le _ _

/-- Under global strict convexity of `f`, parameter-indexed incidences `convexTranslateIncidences`
agree with `setIncidences` against the image curve family `T.image (Real.convexTranslateCurve f)`.
-/
theorem convexTranslateIncidences_eq_setIncidences_image [DecidableEq (Set (ℝ × ℝ))]
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f) (P T : Finset (ℝ × ℝ)) :
    convexTranslateIncidences f P T =
      setIncidences P (T.image (Real.convexTranslateCurve f)) := by
  classical
  have hinj := Real.convexTranslateCurve_injective hf
  rw [convexTranslateIncidences_def, setIncidences_def]
  refine Finset.card_bij (fun pu _ ↦ (pu.1, Real.convexTranslateCurve f pu.2)) ?_ ?_ ?_
  · intro ⟨p, u⟩ hpu
    simp only [Finset.mem_filter, Finset.mem_product] at hpu ⊢
    exact ⟨⟨hpu.1.1, Finset.mem_image_of_mem _ hpu.1.2⟩, hpu.2⟩
  · intro ⟨p₁, u₁⟩ _ ⟨p₂, u₂⟩ _ hEq
    exact Prod.ext (Prod.mk.inj hEq).1 (hinj (Prod.mk.inj hEq).2)
  · intro ⟨p, ℓ⟩ hpℓ
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hpℓ
    obtain ⟨⟨hp, u, hu, rfl⟩, hmem⟩ := hpℓ
    exact ⟨(p, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hu⟩, hmem⟩, rfl⟩

end IncidenceAPI

/-! ### 3. Szemerédi–Trotter Theorem for Convex Curve Translates -/

section SzemerediTrotter

open scoped unitInterval

private abbrev R2 := ℝ × ℝ

private noncomputable def toComplexPt (p : R2) : ℂ :=
  Complex.equivRealProdCLM.symm p

private lemma toComplexPt_injective : Function.Injective toComplexPt :=
  Complex.equivRealProdCLM.symm.injective

private lemma fst_injective_on_curve {f : ℝ → ℝ} {ℓ : Set R2}
    (hℓ : ∃ u : R2, ℓ = Real.convexTranslateCurve f u) {p q : R2}
    (hp : p ∈ ℓ) (hq : q ∈ ℓ) (hx : p.1 = q.1) : p = q := by
  obtain ⟨u, rfl⟩ := hℓ
  rw [Real.mem_convexTranslateCurve_iff] at hp hq
  exact Prod.ext hx (by rw [hp, hq, hx])

private lemma eq_curve_of_mem_of_ne {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {ℓ₁ ℓ₂ : Set R2} (h₁ : ∃ u : R2, ℓ₁ = Real.convexTranslateCurve f u)
    (h₂ : ∃ u : R2, ℓ₂ = Real.convexTranslateCurve f u)
    {p q : R2} (hpq : p ≠ q) (hp₁ : p ∈ ℓ₁) (hq₁ : q ∈ ℓ₁) (hp₂ : p ∈ ℓ₂) (hq₂ : q ∈ ℓ₂) :
    ℓ₁ = ℓ₂ := by
  obtain ⟨u₁, rfl⟩ := h₁; obtain ⟨u₂, rfl⟩ := h₂
  by_contra hne
  exact hpq (Real.eq_of_mem_convexTranslateCurve hf (fun h ↦ hne (congrArg _ h)) hp₁ hq₁ hp₂ hq₂)

private noncomputable def sortedOnCurve (P : Finset R2) (ℓ : Set R2) : List R2 := by
  classical
  let coords : Finset ℝ := (P.filter fun p ↦ p ∈ ℓ).image Prod.fst
  exact coords.sort.map fun r ↦
    if h : ∃ p ∈ P, p ∈ ℓ ∧ p.1 = r then Classical.choose h else (0, 0)

private lemma sortedOnCurve_spec {f : ℝ → ℝ} (P : Finset R2) {ℓ : Set R2}
    (hℓ : ∃ u : R2, ℓ = Real.convexTranslateCurve f u) :
    (∀ p, p ∈ sortedOnCurve P ℓ ↔ p ∈ P ∧ p ∈ ℓ) ∧
      (sortedOnCurve P ℓ).length =
        (by classical exact (P.filter fun p ↦ p ∈ ℓ).card) ∧
      (sortedOnCurve P ℓ).Pairwise (fun p q ↦ p.1 < q.1) := by
  classical
  let S : Finset R2 := P.filter fun p ↦ p ∈ ℓ
  let coords : Finset ℝ := S.image Prod.fst
  let lift : ℝ → R2 := fun r ↦
    if h : ∃ p ∈ P, p ∈ ℓ ∧ p.1 = r then Classical.choose h else (0, 0)
  have hcoord_inj : Set.InjOn Prod.fst (S : Set R2) := fun p hp q hq h ↦
    fst_injective_on_curve hℓ (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 h
  have hlift_spec : ∀ {r : ℝ}, r ∈ coords → lift r ∈ P ∧ lift r ∈ ℓ ∧ (lift r).1 = r := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    have hex : ∃ q ∈ P, q ∈ ℓ ∧ q.1 = p.1 :=
      ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, rfl⟩
    simp only [lift, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hlift_coord : ∀ {p : R2}, p ∈ S → lift p.1 = p := fun hp ↦ by
    have hsp := hlift_spec (Finset.mem_image_of_mem _ hp)
    exact fst_injective_on_curve hℓ hsp.2.1 (Finset.mem_filter.mp hp).2 hsp.2.2
  change (∀ p, p ∈ coords.sort.map lift ↔ _) ∧
    (coords.sort.map lift).length = _ ∧ (coords.sort.map lift).Pairwise _
  refine ⟨fun p ↦ ?_, ?_, ?_⟩
  · simp only [List.mem_map, Finset.mem_sort]
    exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ ⟨(hlift_spec hr).1, (hlift_spec hr).2.1⟩, fun ⟨hpP, hpℓ⟩ ↦
      ⟨p.1, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpP, hpℓ⟩),
        hlift_coord (Finset.mem_filter.mpr ⟨hpP, hpℓ⟩)⟩⟩
  · rw [List.length_map, Finset.length_sort, Finset.card_image_of_injOn hcoord_inj]
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {r₁ r₂} hr₁ hr₂ hlt12 ↦ ?_) coords.sortedLT_sort.pairwise
    rw [(hlift_spec (by simpa [Finset.mem_sort] using hr₁)).2.2,
      (hlift_spec (by simpa [Finset.mem_sort] using hr₂)).2.2]
    exact hlt12

private noncomputable def consecCurveEdgeSet (P : Finset R2) (ℓ : Set R2) :
    Set (Sym2 {p : R2 // p ∈ P}) :=
  {e | ∃ (i : ℕ) (hi : i + 1 < (sortedOnCurve P ℓ).length),
    let a := (sortedOnCurve P ℓ)[i]'(Nat.lt_of_succ_lt hi)
    let b := (sortedOnCurve P ℓ)[i + 1]'hi
    ∃ (ha : a ∈ P) (hb : b ∈ P), e = s(⟨a, ha⟩, ⟨b, hb⟩)}

private lemma consecCurveEdgeSet_endpoints_mem {f : ℝ → ℝ} {P : Finset R2} {ℓ : Set R2}
    (hℓ : ∃ u : R2, ℓ = Real.convexTranslateCurve f u) {u v : {p : R2 // p ∈ P}}
    (he : s(u, v) ∈ consecCurveEdgeSet P ℓ) :
    u.val ∈ ℓ ∧ v.val ∈ ℓ ∧ u ≠ v ∧
      (∀ w : {p : R2 // p ∈ P}, w.val ∈ ℓ →
        ¬ (min u.val.1 v.val.1 < w.val.1 ∧ w.val.1 < max u.val.1 v.val.1)) ∧
      ∃ (i : ℕ) (hi : i + 1 < (sortedOnCurve P ℓ).length) (ha : _) (hb : _),
        s(u, v) = s(⟨(sortedOnCurve P ℓ)[i]'(Nat.lt_of_succ_lt hi), ha⟩,
          ⟨(sortedOnCurve P ℓ)[i + 1]'hi, hb⟩) ∧
          min u.val.1 v.val.1 = ((sortedOnCurve P ℓ)[i]'(Nat.lt_of_succ_lt hi)).1 ∧
          max u.val.1 v.val.1 = ((sortedOnCurve P ℓ)[i + 1]'hi).1 := by
  obtain ⟨hmem, -, hpw_list⟩ := sortedOnCurve_spec P hℓ
  rcases he with ⟨i, hi, haP, hbP, heq⟩
  set S := sortedOnCurve P ℓ
  set a := S[i]'(Nat.lt_of_succ_lt hi); set b := S[i + 1]'hi
  have haL : a ∈ ℓ := ((hmem a).mp (List.getElem_mem _)).2
  have hbL : b ∈ ℓ := ((hmem b).mp (List.getElem_mem _)).2
  have hpw := List.pairwise_iff_getElem.mp hpw_list
  have hab_lt : a.1 < b.1 := hpw i (i + 1) _ hi (Nat.lt_succ_self i)
  have hab_ne : a ≠ b := fun h ↦ ne_of_lt hab_lt (congrArg Prod.fst h)
  have hno : ∀ w : {p : R2 // p ∈ P}, w.val ∈ ℓ → ¬ (a.1 < w.val.1 ∧ w.val.1 < b.1) := by
    intro w hw ⟨h1, h2⟩
    obtain ⟨k, hk, hwk⟩ := List.mem_iff_getElem.mp ((hmem w.val).mpr ⟨w.property, hw⟩)
    have hki : i < k := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
      · exact lt_irrefl _ (hwk ▸ h1)
      · exact lt_asymm h1 (hwk ▸ hpw k i hk (Nat.lt_of_succ_lt hi) hlt)
    have hkj : k < i + 1 := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
      · exact lt_irrefl _ (hwk ▸ h2)
      · exact lt_asymm h2 (hwk ▸ hpw (i + 1) k hi hk hlt)
    omega
  rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hu1 : u.val = a := congrArg Subtype.val hu; have hv1 : v.val = b := congrArg Subtype.val hv
    have hmin : min u.val.1 v.val.1 = a.1 := by rw [hu1, hv1, min_eq_left hab_lt.le]
    have hmax : max u.val.1 v.val.1 = b.1 := by rw [hu1, hv1, max_eq_right hab_lt.le]
    exact ⟨hu1 ▸ haL, hv1 ▸ hbL,
      fun h ↦ hab_ne (hu1.symm.trans ((congrArg Subtype.val h).trans hv1)),
      fun w hw ↦ by rw [hmin, hmax]; exact hno w hw,
      i, hi, haP, hbP, heq, hmin, hmax⟩
  · have hu1 : u.val = b := congrArg Subtype.val hu; have hv1 : v.val = a := congrArg Subtype.val hv
    have hmin : min u.val.1 v.val.1 = a.1 := by rw [hu1, hv1, min_eq_right hab_lt.le]
    have hmax : max u.val.1 v.val.1 = b.1 := by rw [hu1, hv1, max_eq_left hab_lt.le]
    exact ⟨hu1 ▸ hbL, hv1 ▸ haL,
      fun h ↦ hab_ne (hv1.symm.trans ((congrArg Subtype.val h.symm).trans hu1)),
      fun w hw ↦ by rw [hmin, hmax]; exact hno w hw,
      i, hi, haP, hbP, heq, hmin, hmax⟩

private lemma ncard_consecCurveEdgeSet {f : ℝ → ℝ} (P : Finset R2) {ℓ : Set R2}
    (hℓ : ∃ u : R2, ℓ = Real.convexTranslateCurve f u) [DecidablePred fun p : R2 ↦ p ∈ ℓ] :
    (consecCurveEdgeSet P ℓ).ncard = (P.filter fun p ↦ p ∈ ℓ).card - 1 := by
  obtain ⟨hmem, hlen, hpw_list⟩ := sortedOnCurve_spec P hℓ
  have hlen' : (sortedOnCurve P ℓ).length = (P.filter fun p ↦ p ∈ ℓ).card := by
    rw [hlen]; congr 1; ext p; simp
  rw [← hlen']
  let g : Fin ((sortedOnCurve P ℓ).length - 1) → Sym2 {p : R2 // p ∈ P} := fun i ↦
    let hi : i.val + 1 < (sortedOnCurve P ℓ).length := by omega
    let a := (sortedOnCurve P ℓ)[i.val]'(Nat.lt_of_succ_lt hi)
    let b := (sortedOnCurve P ℓ)[i.val + 1]'hi
    s(⟨a, ((hmem a).mp (List.getElem_mem _)).1⟩, ⟨b, ((hmem b).mp (List.getElem_mem _)).1⟩)
  have hrange : consecCurveEdgeSet P ℓ = Set.range g := by
    ext e; constructor
    · rintro ⟨i, hi, _, _, rfl⟩; exact ⟨⟨i, by omega⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, by omega, _, _, rfl⟩
  have hpw := List.pairwise_iff_getElem.mp hpw_list
  have hginj : Function.Injective g := by
    intro i j hij
    have hi : i.val + 1 < (sortedOnCurve P ℓ).length := by omega
    have hj : j.val + 1 < (sortedOnCurve P ℓ).length := by omega
    have h1 := hpw i.val (i.val + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self _)
    have h2 := hpw j.val (j.val + 1) (Nat.lt_of_succ_lt hj) hj (Nat.lt_succ_self _)
    rcases Sym2.eq_iff.mp hij with ⟨ha, _⟩ | ⟨ha, hb⟩
    · have ha' := congrArg Subtype.val ha
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact (ne_of_lt (hpw i.val j.val _ _ hlt) (congrArg Prod.fst ha')).elim
      · exact heq
      · exact (ne_of_lt (hpw j.val i.val _ _ hgt) (congrArg Prod.fst ha'.symm)).elim
    · have ha' : ((sortedOnCurve P ℓ)[i.val]'(Nat.lt_of_succ_lt hi)).1 =
          ((sortedOnCurve P ℓ)[j.val + 1]'hj).1 :=
        congrArg (Prod.fst ∘ Subtype.val) ha
      have hb' : ((sortedOnCurve P ℓ)[i.val + 1]'hi).1 =
          ((sortedOnCurve P ℓ)[j.val]'(Nat.lt_of_succ_lt hj)).1 :=
        congrArg (Prod.fst ∘ Subtype.val) hb
      rw [ha', hb'] at h1
      exact (lt_asymm h1 h2).elim
  rw [hrange, Set.ncard_range_of_injective hginj, Nat.card_eq_fintype_card, Fintype.card_fin]

private noncomputable def curveArc {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f) (u : R2)
    {p q : R2} (hp : p ∈ Real.convexTranslateCurve f u)
    (hq : q ∈ Real.convexTranslateCurve f u) :
    _root_.Path (toComplexPt p) (toComplexPt q) where
  toFun t := toComplexPt
    ((1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1,
      f (((1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1) + u.1) - u.2)
  continuous_toFun := by
    have hfc : Continuous f := Real.continuous_of_strictConvexOn hf
    have hlin : Continuous (fun t : unitInterval ↦ (1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1) :=
      ((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
        (continuous_subtypeVal.mul continuous_const)
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (hlin.prodMk ((hfc.comp (hlin.add continuous_const)).sub continuous_const))
  source' := by
    apply congrArg toComplexPt; ext <;> simp [Real.mem_convexTranslateCurve_iff.mp hp]
  target' := by
    apply congrArg toComplexPt; ext <;> simp [Real.mem_convexTranslateCurve_iff.mp hq]

private lemma curveArc_injective {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f) (u : R2)
    {p q : R2} (hp : p ∈ Real.convexTranslateCurve f u)
    (hq : q ∈ Real.convexTranslateCurve f u) (hpq : p ≠ q) :
    Function.Injective (curveArc hf u hp hq) := by
  have hxne : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr fun hx ↦
    hpq (fst_injective_on_curve ⟨u, rfl⟩ hp hq hx.symm)
  intro s t hst
  have hre : (1 - (s : ℝ)) * p.1 + (s : ℝ) * q.1 = (1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1 :=
    congrArg (Prod.fst ∘ Complex.equivRealProdCLM) hst
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp
    (show ((s : ℝ) - (t : ℝ)) * (q.1 - p.1) = 0 by linarith)).resolve_right hxne))

private lemma curveArc_range_symm {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {u p q : R2} (hp : p ∈ Real.convexTranslateCurve f u)
    (hq : q ∈ Real.convexTranslateCurve f u) :
    Set.range (curveArc hf u hq hp) = Set.range (curveArc hf u hp hq) := by
  ext z; simp only [Set.mem_range]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨⟨1 -
      (t : ℝ), ⟨sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩⟩, ?_⟩,
    fun ⟨t, ht⟩ ↦ ⟨⟨1 - (t : ℝ), ⟨sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩⟩, ?_⟩⟩
  · rw [← ht]
    have hcomb : (1 - (1 - (t : ℝ))) * p.1 + (1 - (t : ℝ)) * q.1 =
        (1 - (t : ℝ)) * q.1 + (t : ℝ) * p.1 := by ring
    change toComplexPt ((1 - (1 - (t : ℝ))) * p.1 + (1 - (t : ℝ)) * q.1,
      f (((1 - (1 - (t : ℝ))) * p.1 + (1 - (t : ℝ)) * q.1) + u.1) - u.2) = _
    rw [hcomb]; rfl
  · rw [← ht]
    have hcomb : (1 - (1 - (t : ℝ))) * q.1 + (1 - (t : ℝ)) * p.1 =
        (1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1 := by ring
    change toComplexPt ((1 - (1 - (t : ℝ))) * q.1 + (1 - (t : ℝ)) * p.1,
      f (((1 - (1 - (t : ℝ))) * q.1 + (1 - (t : ℝ)) * p.1) + u.1) - u.2) = _
    rw [hcomb]; rfl

private lemma mem_curveArc_image_Ioo_iff {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    (u : R2) {p q : R2} (hp : p ∈ Real.convexTranslateCurve f u)
    (hq : q ∈ Real.convexTranslateCurve f u) (hpq : p ≠ q) (z : ℂ) :
    z ∈ curveArc hf u hp hq '' Set.Ioo (0 : unitInterval) 1 ↔
      (Complex.equivRealProdCLM z) ∈ Real.convexTranslateCurve f u ∧
        min p.1 q.1 < (Complex.equivRealProdCLM z).1 ∧
        (Complex.equivRealProdCLM z).1 < max p.1 q.1 := by
  have hxne : p.1 ≠ q.1 := fun hx ↦ hpq (fst_injective_on_curve ⟨u, rfl⟩ hp hq hx)
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    have hpt_eq : Complex.equivRealProdCLM (curveArc hf u hp hq t) =
        ((1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1,
          f (((1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1) + u.1) - u.2) :=
      Complex.equivRealProdCLM.apply_symm_apply _
    rw [hpt_eq]
    refine ⟨rfl, ?_⟩
    dsimp only
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]; constructor <;> nlinarith
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]; constructor <;> nlinarith
  · rintro ⟨hpt, hmin, hmax⟩
    set pt := Complex.equivRealProdCLM z
    set s : ℝ := (pt.1 - p.1) / (q.1 - p.1)
    have hs_bounds : 0 < s ∧ s < 1 := by
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · rw [min_eq_left hlt.le] at hmin; rw [max_eq_right hlt.le] at hmax
        exact ⟨div_pos (sub_pos.mpr hmin) (sub_pos.mpr hlt),
          (div_lt_one (sub_pos.mpr hlt)).mpr (by linarith)⟩
      · rw [min_eq_right hgt.le] at hmin; rw [max_eq_left hgt.le] at hmax
        have hs_eq : s = (p.1 - pt.1) / (p.1 - q.1) := by
          dsimp [s]
          rw [show pt.1 - p.1 = -(p.1 - pt.1) by ring,
            show q.1 - p.1 = -(p.1 - q.1) by ring, neg_div_neg_eq]
        rw [hs_eq]
        exact ⟨div_pos (sub_pos.mpr hmax) (sub_pos.mpr hgt),
          (div_lt_one (sub_pos.mpr hgt)).mpr (by linarith)⟩
    refine ⟨⟨s, ⟨hs_bounds.1.le, hs_bounds.2.le⟩⟩, ⟨hs_bounds.1, hs_bounds.2⟩, ?_⟩
    have hcomb : (1 - s) * p.1 + s * q.1 = pt.1 := by
      calc (1 - s) * p.1 + s * q.1 = p.1 + s * (q.1 - p.1) := by ring
        _ = p.1 + (pt.1 - p.1) := by rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hxne.symm)]
        _ = pt.1 := by ring
    change toComplexPt ((1 - s) * p.1 + s * q.1,
      f (((1 - s) * p.1 + s * q.1) + u.1) - u.2) = z
    rw [hcomb, ← Real.mem_convexTranslateCurve_iff.mp hpt, Prod.eta, toComplexPt,
      Complex.equivRealProdCLM.symm_apply_apply]

private noncomputable def curveIncidenceGraph {f : ℝ → ℝ} (P : Finset R2) (L : Finset (Set R2))
    (hL : ∀ ℓ ∈ L, ∃ u : R2, ℓ = Real.convexTranslateCurve f u) :
    SimpleGraph {p : R2 // p ∈ P} where
  Adj u v := ∃ ℓ ∈ L, s(u, v) ∈ consecCurveEdgeSet P ℓ
  symm := ⟨fun _ _ ⟨ℓ, hℓ, he⟩ ↦ ⟨ℓ, hℓ, by rwa [Sym2.eq_swap]⟩⟩
  loopless :=
    ⟨fun _ ⟨ℓ, hℓ, he⟩ ↦ (consecCurveEdgeSet_endpoints_mem (hL ℓ hℓ) he).2.2.1 rfl⟩

private lemma consecCurveEdgeSet_disjoint {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {P : Finset R2} {ℓ₁ ℓ₂ : Set R2}
    (h₁ : ∃ u : R2, ℓ₁ = Real.convexTranslateCurve f u)
    (h₂ : ∃ u : R2, ℓ₂ = Real.convexTranslateCurve f u) (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (consecCurveEdgeSet P ℓ₁) (consecCurveEdgeSet P ℓ₂) := by
  rw [Set.disjoint_left]; intro e he₁ he₂
  induction e using Sym2.ind with | _ u v =>
  obtain ⟨hu₁, hv₁, huv, -⟩ := consecCurveEdgeSet_endpoints_mem h₁ he₁
  obtain ⟨hu₂, hv₂, -, -⟩ := consecCurveEdgeSet_endpoints_mem h₂ he₂
  exact hne (eq_curve_of_mem_of_ne hf h₁ h₂ (fun h ↦ huv (Subtype.ext h)) hu₁ hv₁ hu₂ hv₂)

private lemma ncard_edgeSet_curveIncidenceGraph {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {P : Finset R2} {L : Finset (Set R2)}
    (hL : ∀ ℓ ∈ L, ∃ u : R2, ℓ = Real.convexTranslateCurve f u) :
    setIncidences P L ≤ (curveIncidenceGraph P L hL).edgeSet.ncard + L.card := by
  classical
  have hedge : (curveIncidenceGraph P L hL).edgeSet =
      ⋃ ℓ ∈ (L : Set (Set R2)), consecCurveEdgeSet P ℓ := by
    ext e; induction e using Sym2.ind with | _ u v => simp [curveIncidenceGraph]
  have hsum : (curveIncidenceGraph P L hL).edgeSet.ncard =
      ∑ ℓ ∈ L, (consecCurveEdgeSet P ℓ).ncard := by
    rw [hedge]
    have hdisj : (L : Set (Set R2)).PairwiseDisjoint (consecCurveEdgeSet P) :=
      fun _ h₁ _ h₂ hne ↦ consecCurveEdgeSet_disjoint hf (hL _ h₁) (hL _ h₂) hne
    have hfin : ∀ ℓ ∈ L, (consecCurveEdgeSet P ℓ).Finite := fun _ _ ↦ Set.toFinite _
    clear hedge hL
    induction L using Finset.induction_on with
    | empty => simp
    | @insert ℓ L' hnot ih =>
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hnot]
      have hdisj_ins : Disjoint (consecCurveEdgeSet P ℓ)
          (⋃ ℓ' ∈ (L' : Set (Set R2)), consecCurveEdgeSet P ℓ') :=
        Set.disjoint_iUnion₂_right.mpr fun ℓ' hℓ' ↦ hdisj (Finset.mem_insert_self ℓ L')
          (Finset.mem_insert_of_mem hℓ') (fun h ↦ hnot (h ▸ hℓ'))
      rw [Set.ncard_union_eq hdisj_ins (hfin ℓ (Finset.mem_insert_self _ _))
        (Set.Finite.biUnion (Finset.finite_toSet L') fun ℓ' hℓ' ↦
          hfin ℓ' (Finset.mem_insert_of_mem hℓ')),
        ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
          (fun ℓ' hℓ' ↦ hfin ℓ' (Finset.mem_insert_of_mem hℓ'))]
  rw [setIncidences_eq_sum_sets, hsum, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
  rw [ncard_consecCurveEdgeSet P (hL ℓ hℓ)]; omega

private noncomputable def curveEdgeDrawing {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {P : Finset R2} {L : Finset (Set R2)}
    (hL : ∀ ℓ ∈ L, ∃ u : R2, ℓ = Real.convexTranslateCurve f u)
    {a b : {p : R2 // p ∈ P}} (h : (curveIncidenceGraph P L hL).Adj a b) :
    _root_.Path (toComplexPt a.val) (toComplexPt b.val) :=
  let ℓ := Classical.choose h
  let hℓL : ℓ ∈ L := (Classical.choose_spec h).1
  let he : s(a, b) ∈ consecCurveEdgeSet P ℓ := (Classical.choose_spec h).2
  let u := Classical.choose (hL ℓ hℓL)
  let hu : ℓ = Real.convexTranslateCurve f u := Classical.choose_spec (hL ℓ hℓL)
  let hend := consecCurveEdgeSet_endpoints_mem (hL ℓ hℓL) he
  curveArc hf u (hu ▸ hend.1) (hu ▸ hend.2.1)

private lemma curveEdgeDrawing_eq_curveArc {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {P : Finset R2} {L : Finset (Set R2)}
    (hL : ∀ ℓ ∈ L, ∃ u : R2, ℓ = Real.convexTranslateCurve f u)
    {a b : {p : R2 // p ∈ P}} (h : (curveIncidenceGraph P L hL).Adj a b)
    {u : R2} (ha : a.val ∈ Real.convexTranslateCurve f u)
    (hb : b.val ∈ Real.convexTranslateCurve f u) :
    curveEdgeDrawing hf hL h = curveArc hf u ha hb := by
  dsimp only [curveEdgeDrawing]
  set ℓ₀ := Classical.choose h
  set hℓ₀ : ℓ₀ ∈ L := (Classical.choose_spec h).1
  set he₀ : s(a, b) ∈ consecCurveEdgeSet P ℓ₀ := (Classical.choose_spec h).2
  set u₀ := Classical.choose (hL ℓ₀ hℓ₀)
  set hu₀ : ℓ₀ = Real.convexTranslateCurve f u₀ := Classical.choose_spec (hL ℓ₀ hℓ₀)
  have hend := consecCurveEdgeSet_endpoints_mem (hL ℓ₀ hℓ₀) he₀
  have ha₀ : a.val ∈ Real.convexTranslateCurve f u₀ := hu₀ ▸ hend.1
  have hb₀ : b.val ∈ Real.convexTranslateCurve f u₀ := hu₀ ▸ hend.2.1
  have hab : a.val ≠ b.val := fun hval ↦ hend.2.2.1 (Subtype.ext hval)
  have hu_eq : u₀ = u := by
    by_contra hne
    exact hab (Real.eq_of_mem_convexTranslateCurve hf hne ha₀ hb₀ ha hb)
  subst hu_eq; rfl

private lemma mem_open_curveEdge_iff {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {P : Finset R2} {L : Finset (Set R2)}
    (hL : ∀ ℓ ∈ L, ∃ u : R2, ℓ = Real.convexTranslateCurve f u)
    {a b : {p : R2 // p ∈ P}} (h : (curveIncidenceGraph P L hL).Adj a b)
    {ℓ : Set R2} (hℓ : ℓ ∈ L) (he : s(a, b) ∈ consecCurveEdgeSet P ℓ) (z : ℂ) :
    z ∈ curveEdgeDrawing hf hL h '' Set.Ioo (0 : unitInterval) 1 ↔
      (Complex.equivRealProdCLM z) ∈ ℓ ∧
        min a.val.1 b.val.1 < (Complex.equivRealProdCLM z).1 ∧
        (Complex.equivRealProdCLM z).1 < max a.val.1 b.val.1 := by
  obtain ⟨u, rfl⟩ := hL ℓ hℓ
  obtain ⟨ha, hb, hab, -⟩ := consecCurveEdgeSet_endpoints_mem ⟨u, rfl⟩ he
  rw [curveEdgeDrawing_eq_curveArc hf hL h ha hb]
  exact mem_curveArc_image_Ioo_iff hf u ha hb (fun hval ↦ hab (Subtype.ext hval)) z

private lemma disjoint_open_arc_same_curve {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {P : Finset R2} {L : Finset (Set R2)}
    (hL : ∀ ℓ ∈ L, ∃ u : R2, ℓ = Real.convexTranslateCurve f u)
    {ℓ : Set R2} (hℓ : ℓ ∈ L) {u₁ v₁ u₂ v₂ : {p : R2 // p ∈ P}}
    (h₁ : (curveIncidenceGraph P L hL).Adj u₁ v₁)
    (h₂ : (curveIncidenceGraph P L hL).Adj u₂ v₂)
    (he₁ : s(u₁, v₁) ∈ consecCurveEdgeSet P ℓ) (he₂ : s(u₂, v₂) ∈ consecCurveEdgeSet P ℓ)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    Disjoint (curveEdgeDrawing hf hL h₁ '' Set.Ioo (0 : unitInterval) 1)
      (curveEdgeDrawing hf hL h₂ '' Set.Ioo (0 : unitInterval) 1) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  obtain ⟨_, hm₁⟩ := (mem_open_curveEdge_iff hf hL h₁ hℓ he₁ z).mp hz₁
  obtain ⟨_, hm₂⟩ := (mem_open_curveEdge_iff hf hL h₂ hℓ he₂ z).mp hz₂
  obtain ⟨-, -, -, -, i, hi, _, _, hs₁, hmin₁, hmax₁⟩ :=
    consecCurveEdgeSet_endpoints_mem (hL ℓ hℓ) he₁
  obtain ⟨-, -, -, -, j, hj, _, _, hs₂, hmin₂, hmax₂⟩ :=
    consecCurveEdgeSet_endpoints_mem (hL ℓ hℓ) he₂
  rw [hmin₁, hmax₁] at hm₁; rw [hmin₂, hmax₂] at hm₂
  have hpw := List.pairwise_iff_getElem.mp (sortedOnCurve_spec P (hL ℓ hℓ)).2.2
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle : ((sortedOnCurve P ℓ)[i + 1]'hi).1 ≤
        ((sortedOnCurve P ℓ)[j]'(Nat.lt_of_succ_lt hj)).1 := by
      rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hlt
      · exact le_rfl
      · exact (hpw (i + 1) j hi (Nat.lt_of_succ_lt hj) hlt).le
    linarith [hm₁.2, hm₂.1]
  · exact hne (hs₁.trans hs₂.symm)
  · have hle : ((sortedOnCurve P ℓ)[j + 1]'hj).1 ≤
        ((sortedOnCurve P ℓ)[i]'(Nat.lt_of_succ_lt hi)).1 := by
      rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with rfl | hlt
      · exact le_rfl
      · exact (hpw (j + 1) i hj (Nat.lt_of_succ_lt hi) hlt).le
    linarith [hm₂.2, hm₁.1]

private lemma isGoodDrawing_curveIncidenceGraph {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {P : Finset R2} {L : Finset (Set R2)}
    (hL : ∀ ℓ ∈ L, ∃ u : R2, ℓ = Real.convexTranslateCurve f u) :
    (curveIncidenceGraph P L hL).IsGoodDrawing (fun p ↦ toComplexPt p.val)
      (fun _ _ h ↦ curveEdgeDrawing hf hL h) := by
  have hν : Function.Injective (fun p : {p : R2 // p ∈ P} ↦ toComplexPt p.val) :=
    toComplexPt_injective.comp Subtype.val_injective
  refine ⟨hν, ?_, ?_, ?_, ?_⟩
  · intro a b h
    dsimp only
    have ⟨ℓ, hℓ, he⟩ := h
    obtain ⟨u, hu⟩ := hL ℓ hℓ
    obtain ⟨ha, hb, hab, -⟩ := consecCurveEdgeSet_endpoints_mem ⟨u, hu⟩ he
    rw [curveEdgeDrawing_eq_curveArc hf hL h (hu ▸ ha) (hu ▸ hb)]
    exact curveArc_injective hf u (hu ▸ ha) (hu ▸ hb) (fun hv ↦ hab (Subtype.ext hv))
  · intro a b h
    dsimp only
    have ⟨ℓ, hℓ, he⟩ := h
    obtain ⟨u, hu⟩ := hL ℓ hℓ
    obtain ⟨ha, hb, -, -⟩ := consecCurveEdgeSet_endpoints_mem ⟨u, hu⟩ he
    rw [curveEdgeDrawing_eq_curveArc hf hL h (hu ▸ ha) (hu ▸ hb),
      curveEdgeDrawing_eq_curveArc hf hL h.symm (hu ▸ hb) (hu ▸ ha)]
    exact curveArc_range_symm hf (hu ▸ ha) (hu ▸ hb)
  · intro a b h w hmem
    have ⟨ℓ, hℓ, he⟩ := h
    obtain ⟨hw_mem, hmin, hmax⟩ :=
        (mem_open_curveEdge_iff hf hL h hℓ he (toComplexPt w.val)).mp hmem
    rw [toComplexPt, Complex.equivRealProdCLM.apply_symm_apply] at hw_mem hmin hmax
    exact (consecCurveEdgeSet_endpoints_mem (hL ℓ hℓ) he).2.2.2.1 w hw_mem ⟨hmin, hmax⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne ⟨w, hw₁, hw₂⟩
    have ⟨ℓ₁, hℓ₁, he₁⟩ := h₁; have ⟨ℓ₂, hℓ₂, he₂⟩ := h₂
    by_cases heq_ℓ : ℓ₁ = ℓ₂
    · subst heq_ℓ; exact disjoint_open_arc_same_curve hf hL hℓ₁ h₁ h₂ he₁ he₂ hne
    · rw [Set.disjoint_left]; intro z hz₁ hz₂
      obtain ⟨hzℓ₁, hmin₁, hmax₁⟩ := (mem_open_curveEdge_iff hf hL h₁ hℓ₁ he₁ z).mp hz₁
      obtain ⟨hzℓ₂, -, -⟩ := (mem_open_curveEdge_iff hf hL h₂ hℓ₂ he₂ z).mp hz₂
      obtain ⟨hu₁, hv₁, -, -⟩ := consecCurveEdgeSet_endpoints_mem (hL ℓ₁ hℓ₁) he₁
      obtain ⟨hu₂, hv₂, -, -⟩ := consecCurveEdgeSet_endpoints_mem (hL ℓ₂ hℓ₂) he₂
      have hwℓ₁ : w.val ∈ ℓ₁ := by rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> assumption
      have hwℓ₂ : w.val ∈ ℓ₂ := by rcases Sym2.mem_iff.mp hw₂ with rfl | rfl <;> assumption
      have hzw : Complex.equivRealProdCLM z ≠ w.val := by
        intro heq; rw [heq] at hmin₁ hmax₁
        rcases le_total u₁.val.1 v₁.val.1 with hle | hle
        · rw [min_eq_left hle] at hmin₁; rw [max_eq_right hle] at hmax₁
          rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> linarith
        · rw [min_eq_right hle] at hmin₁; rw [max_eq_left hle] at hmax₁
          rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> linarith
      exact heq_ℓ (eq_curve_of_mem_of_ne hf (hL ℓ₁ hℓ₁) (hL ℓ₂ hℓ₂)
        hzw hzℓ₁ hwℓ₁ hzℓ₂ hwℓ₂)

private lemma eq_edges_of_same_crossing_curves {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {P : Finset R2} {L : Finset (Set R2)}
    (hL : ∀ ℓ ∈ L, ∃ u : R2, ℓ = Real.convexTranslateCurve f u)
    {ℓ₁ ℓ₂ : Set R2} (hℓ₁ : ℓ₁ ∈ L) (hℓ₂ : ℓ₂ ∈ L) (hneℓ : ℓ₁ ≠ ℓ₂)
    {p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : {p : R2 // p ∈ P}}
    (hp₁ : (curveIncidenceGraph P L hL).Adj p₁ q₁)
    (hr₁ : (curveIncidenceGraph P L hL).Adj r₁ s₁)
    (hp₂ : (curveIncidenceGraph P L hL).Adj p₂ q₂)
    (hr₂ : (curveIncidenceGraph P L hL).Adj r₂ s₂)
    {w₁ w₂ : ℂ}
    (hpq₁ : s(p₁, q₁) ∈ consecCurveEdgeSet P ℓ₁)
    (hrs₁ : s(r₁, s₁) ∈ consecCurveEdgeSet P ℓ₂)
    (hw₁p : w₁ ∈ curveEdgeDrawing hf hL hp₁ '' Set.Ioo (0 : unitInterval) 1)
    (hw₁r : w₁ ∈ curveEdgeDrawing hf hL hr₁ '' Set.Ioo (0 : unitInterval) 1)
    (hpq₂ : s(p₂, q₂) ∈ consecCurveEdgeSet P ℓ₁)
    (hrs₂ : s(r₂, s₂) ∈ consecCurveEdgeSet P ℓ₂)
    (hw₂p : w₂ ∈ curveEdgeDrawing hf hL hp₂ '' Set.Ioo (0 : unitInterval) 1)
    (hw₂r : w₂ ∈ curveEdgeDrawing hf hL hr₂ '' Set.Ioo (0 : unitInterval) 1) :
    s(p₁, q₁) = s(p₂, q₂) ∧ s(r₁, s₁) = s(r₂, s₂) := by
  have hx₁_1 := ((mem_open_curveEdge_iff hf hL hp₁ hℓ₁ hpq₁ w₁).mp hw₁p).1
  have hx₁_2 := ((mem_open_curveEdge_iff hf hL hr₁ hℓ₂ hrs₁ w₁).mp hw₁r).1
  have hx₂_1 := ((mem_open_curveEdge_iff hf hL hp₂ hℓ₁ hpq₂ w₂).mp hw₂p).1
  have hx₂_2 := ((mem_open_curveEdge_iff hf hL hr₂ hℓ₂ hrs₂ w₂).mp hw₂r).1
  have hpt_eq : Complex.equivRealProdCLM w₁ = Complex.equivRealProdCLM w₂ := by
    by_contra hne_pt
    exact hneℓ (eq_curve_of_mem_of_ne hf (hL ℓ₁ hℓ₁) (hL ℓ₂ hℓ₂)
      hne_pt hx₁_1 hx₂_1 hx₁_2 hx₂_2)
  have hw_eq : w₁ = w₂ := Complex.equivRealProdCLM.injective hpt_eq
  refine ⟨?_, ?_⟩
  · by_contra hne_e
    exact Set.disjoint_left.mp (disjoint_open_arc_same_curve hf hL hℓ₁ hp₁ hp₂ hpq₁ hpq₂ hne_e)
      hw₁p (hw_eq ▸ hw₂p)
  · by_contra hne_e
    exact Set.disjoint_left.mp (disjoint_open_arc_same_curve hf hL hℓ₂ hr₁ hr₂ hrs₁ hrs₂ hne_e)
      hw₁r (hw_eq ▸ hw₂r)

private lemma pairCrossingCount_curveIncidenceGraph_le {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) {P : Finset R2} {L : Finset (Set R2)}
    (hL : ∀ ℓ ∈ L, ∃ u : R2, ℓ = Real.convexTranslateCurve f u) :
    2 * (curveIncidenceGraph P L hL).pairCrossingCount (fun p ↦ toComplexPt p.val)
      (fun _ _ h ↦ curveEdgeDrawing hf hL h) ≤ L.card ^ 2 := by
  classical
  set G := curveIncidenceGraph P L hL
  set ν : {p : R2 // p ∈ P} → ℂ := fun p ↦ toComplexPt p.val
  set γ : ∀ ⦃u v : {p : R2 // p ∈ P}⦄, G.Adj u v → _root_.Path (ν u) (ν v) :=
    fun _ _ h ↦ curveEdgeDrawing hf hL h
  have hedge_curve : ∀ e : Sym2 {p : R2 // p ∈ P}, e ∈ G.edgeSet →
      ∃ ℓ ∈ L, e ∈ consecCurveEdgeSet P ℓ := fun e he ↦ by
    induction e using Sym2.ind with | _ u v => exact he
  let edgeCurve : Sym2 {p : R2 // p ∈ P} → Set R2 := fun e ↦
    if h : e ∈ G.edgeSet then Classical.choose (hedge_curve e h) else ∅
  have hMem : ∀ {e}, (h : e ∈ G.edgeSet) → edgeCurve e ∈ L := fun h ↦ by
    simp only [edgeCurve, h, ↓reduceDIte]; exact (Classical.choose_spec (hedge_curve _ h)).1
  have hCon : ∀ {e}, (h : e ∈ G.edgeSet) → e ∈ consecCurveEdgeSet P (edgeCurve e) := fun h ↦ by
    simp only [edgeCurve, h, ↓reduceDIte]; exact (Classical.choose_spec (hedge_curve _ h)).2
  set C : Set (Sym2 (Sym2 {p : R2 // p ∈ P})) := {q | G.EdgePairCrosses ν γ q}
  set target : Finset (Sym2 (Set R2)) := L.offDiag.image fun p ↦ s(p.1, p.2)
  have hmap_mem : ∀ q ∈ C, Sym2.map edgeCurve q ∈ (target : Set (Sym2 (Set R2))) := by
    rintro q ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, z, hz₁, hz₂⟩
    have h₁' : s(u₁, v₁) ∈ G.edgeSet := h₁; have h₂' : s(u₂, v₂) ∈ G.edgeSet := h₂
    have hℓ₁_mem : edgeCurve s(u₁, v₁) ∈ L := hMem h₁'
    have hℓ_ne : edgeCurve s(u₁, v₁) ≠ edgeCurve s(u₂, v₂) := fun heq ↦
      Set.disjoint_left.mp (disjoint_open_arc_same_curve hf hL hℓ₁_mem h₁ h₂
        (hCon h₁') (heq ▸ hCon h₂') hne) hz₁ hz₂
    simp only [target, Finset.mem_coe, Finset.mem_image, Finset.mem_offDiag, Sym2.map_mk]
    exact ⟨(edgeCurve s(u₁, v₁), edgeCurve s(u₂, v₂)), ⟨hℓ₁_mem, hMem h₂', hℓ_ne⟩, rfl⟩
  have hmap_inj : Set.InjOn (Sym2.map edgeCurve) C := by
    rintro _ ⟨a₁, b₁, c₁, d₁, hab₁, hcd₁, rfl, hne₁, z₁, hz₁a, hz₁c⟩
      _ ⟨a₂, b₂, c₂, d₂, hab₂, hcd₂, rfl, hne₂, z₂, hz₂a, hz₂c⟩ heq
    have hab₁' : s(a₁, b₁) ∈ G.edgeSet := hab₁; have hcd₁' : s(c₁, d₁) ∈ G.edgeSet := hcd₁
    have hab₂' : s(a₂, b₂) ∈ G.edgeSet := hab₂; have hcd₂' : s(c₂, d₂) ∈ G.edgeSet := hcd₂
    have hℓab₁ := hMem hab₁'; have hℓcd₁ := hMem hcd₁'
    have hne_ℓ₁ : edgeCurve s(a₁, b₁) ≠ edgeCurve s(c₁, d₁) := fun h ↦
      Set.disjoint_left.mp (disjoint_open_arc_same_curve hf hL hℓab₁ hab₁ hcd₁
        (hCon hab₁') (h ▸ hCon hcd₁') hne₁) hz₁a hz₁c
    simp only [Sym2.map_mk] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨he₁, he₂⟩ :=
        eq_edges_of_same_crossing_curves hf hL hℓab₁ hℓcd₁ hne_ℓ₁ hab₁ hcd₁ hab₂ hcd₂
          (hCon hab₁') (hCon hcd₁') hz₁a hz₁c (h1 ▸ hCon hab₂') (h2 ▸ hCon hcd₂') hz₂a hz₂c
      rw [he₁, he₂]
    · obtain ⟨he₁, he₂⟩ :=
        eq_edges_of_same_crossing_curves hf hL hℓab₁ hℓcd₁ hne_ℓ₁ hab₁ hcd₁ hcd₂ hab₂
          (hCon hab₁') (hCon hcd₁') hz₁a hz₁c (h1 ▸ hCon hcd₂') (h2 ▸ hCon hab₂') hz₂c hz₂a
      rw [he₁, he₂, Sym2.eq_swap]
  have hC_le : C.ncard ≤ target.card := by
    rw [← Set.ncard_coe_finset, ← hmap_inj.ncard_image]
    exact Set.ncard_le_ncard (Set.image_subset_iff.mpr hmap_mem) (Finset.finite_toSet target)
  have htarget_card : 2 * target.card ≤ L.offDiag.card := by
    have hfib : ∑ e ∈ target, (L.offDiag.filter fun p ↦ s(p.1, p.2) = e).card = L.offDiag.card :=
      (Finset.sum_card_fiberwise_eq_card_filter _ _ _).trans (by
        rw [Finset.filter_true_of_mem]
        intro p hp; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    rw [← hfib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e he ↦ ?_
    obtain ⟨⟨ℓ₁, ℓ₂⟩, hp, rfl⟩ := Finset.mem_image.mp he
    have hne : ℓ₁ ≠ ℓ₂ := (Finset.mem_offDiag.mp hp).2.2
    have hsub : ({(ℓ₁, ℓ₂), (ℓ₂, ℓ₁)} : Finset _) ⊆
        L.offDiag.filter fun p ↦ s(p.1, p.2) = s(ℓ₁, ℓ₂) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hp, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨(Finset.mem_offDiag.mp hp).2.1, (Finset.mem_offDiag.mp hp).1, hne.symm⟩, Sym2.eq_swap⟩
    calc 2 = ({(ℓ₁, ℓ₂), (ℓ₂, ℓ₁)} : Finset _).card :=
            (Finset.card_pair (fun h ↦ hne (congrArg Prod.fst h))).symm
      _ ≤ (L.offDiag.filter fun p ↦ s(p.1, p.2) = s(ℓ₁, ℓ₂)).card := Finset.card_le_card hsub
  have hoff_le : L.offDiag.card ≤ L.card ^ 2 := by
    rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _
  change 2 * C.ncard ≤ L.card ^ 2; omega

/-- **Szemerédi–Trotter Theorem for Strictly Convex Curve Translates**: for any globally strictly
convex function `f : ℝ → ℝ`, finite planar point set `P : Finset (ℝ × ℝ)`, and finite family `L`
of distinct curves of the form `Real.convexTranslateCurve f u`,
$$I(P, L) \le 4 |P|^{2/3} |L|^{2/3} + 4 |P| + |L|.$$ -/
theorem setIncidences_le_szemerediTrotter_of_strictConvexOn {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) (P : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ)))
    (hL : ∀ ℓ ∈ L, ∃ u : ℝ × ℝ, ℓ = Real.convexTranslateCurve f u) :
    (setIncidences P L : ℝ) ≤
      4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) +
        4 * (P.card : ℝ) + (L.card : ℝ) := by
  set G := curveIncidenceGraph P L hL
  have hV : Nat.card {p : R2 // p ∈ P} = P.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hI_le : setIncidences P L ≤ G.edgeSet.ncard + L.card :=
    ncard_edgeSet_curveIncidenceGraph hf hL
  by_cases hsparse : G.edgeSet.ncard < 4 * P.card
  · have hreal : (setIncidences P L : ℝ) ≤ 4 * (P.card : ℝ) + (L.card : ℝ) := by
      exact_mod_cast (show setIncidences P L ≤ 4 * P.card + L.card by omega)
    have hnonneg : 0 ≤ 4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) := by
      positivity
    linarith
  · push Not at hsparse
    have hcross_lemma : G.edgeSet.ncard ^ 3 ≤ 64 * G.pairCrossingNumber * P.card ^ 2 := by
      rw [← hV]
      exact SimpleGraph.ncard_edgeSet_pow_three_le_pairCrossingNumber G (hV.symm ▸ hsparse)
    have hcr_le : 2 * G.pairCrossingNumber ≤ L.card ^ 2 :=
      (Nat.mul_le_mul_left 2 (isGoodDrawing_curveIncidenceGraph hf hL).pairCrossingNumber_le).trans
        (pairCrossingCount_curveIncidenceGraph_le hf hL)
    have hcube_nat : G.edgeSet.ncard ^ 3 ≤ 32 * L.card ^ 2 * P.card ^ 2 := by
      have h2 : 2 * G.edgeSet.ncard ^ 3 ≤ 2 * (32 * L.card ^ 2 * P.card ^ 2) := by
        calc 2 * G.edgeSet.ncard ^ 3
            ≤ 2 * (64 * G.pairCrossingNumber * P.card ^ 2) := Nat.mul_le_mul_left 2 hcross_lemma
          _ = 64 * (2 * G.pairCrossingNumber) * P.card ^ 2 := by ring
          _ ≤ 64 * L.card ^ 2 * P.card ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hcr_le)
          _ = 2 * (32 * L.card ^ 2 * P.card ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by decide)
    have hcube_real : (G.edgeSet.ncard : ℝ) ^ 3 ≤
        (4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
      have h32 : (G.edgeSet.ncard : ℝ) ^ 3 ≤ 32 * (L.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2 := by
        exact_mod_cast hcube_nat
      have hrhs : (4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 =
          64 * (P.card : ℝ) ^ 2 * (L.card : ℝ) ^ 2 := by
        have hP : ((P.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (P.card : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        have hL' : ((L.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (L.card : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        rw [mul_pow, mul_pow, hP, hL']; norm_num
      rw [hrhs]; nlinarith [sq_nonneg (P.card : ℝ), sq_nonneg (L.card : ℝ)]
    have hE_le : (G.edgeSet.ncard : ℝ) ≤
        4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) := by
      by_contra hgt; push Not at hgt
      have : (4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 <
          (G.edgeSet.ncard : ℝ) ^ 3 := pow_lt_pow_left₀ hgt (by positivity) (by decide)
      linarith
    have hI_real : (setIncidences P L : ℝ) ≤ (G.edgeSet.ncard : ℝ) + (L.card : ℝ) := by
      exact_mod_cast hI_le
    linarith [show (0 : ℝ) ≤ 4 * (P.card : ℝ) by positivity]

/-- **Szemerédi–Trotter Parameter-Incidence Bound for Convex Curve Translates**: for any globally
strictly convex function `f : ℝ → ℝ` and finite sets `P, T : Finset (ℝ × ℝ)`,
$$I_f(P, T) \le 4 |P|^{2/3} |T|^{2/3} + 4 |P| + |T|.$$ -/
theorem convexTranslateIncidences_le_szemerediTrotter {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) (P T : Finset (ℝ × ℝ)) :
    (convexTranslateIncidences f P T : ℝ) ≤
      4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (T.card : ℝ) ^ (2 / 3 : ℝ) +
        4 * (P.card : ℝ) + (T.card : ℝ) := by
  classical
  let L : Finset (Set (ℝ × ℝ)) := T.image (Real.convexTranslateCurve f)
  have hL_card : L.card = T.card :=
    Finset.card_image_of_injective T (Real.convexTranslateCurve_injective hf)
  have hL_mem : ∀ ℓ ∈ L, ∃ u : ℝ × ℝ, ℓ = Real.convexTranslateCurve f u := fun ℓ hℓ ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hℓ
    exact ⟨u, rfl⟩
  rw [convexTranslateIncidences_eq_setIncidences_image hf P T, ← hL_card]
  exact setIncidences_le_szemerediTrotter_of_strictConvexOn hf P L hL_mem

end SzemerediTrotter

/-! ### 4. Elekes–Nathanson–Ruzsa Convex Sumset and Difference-Set Bounds -/

section ElekesNathansonRuzsa

private lemma enr_algebraic_step {m b s : ℝ} (hm : 2 ≤ m) (hb : 1 ≤ b) (hs : 0 ≤ s)
    (hST : m ^ 2 * b ≤ 4 * (m * s) ^ (2 / 3 : ℝ) * (m * b) ^ (2 / 3 : ℝ) + 4 * (m * s) + m * b) :
    (1 / 64 : ℝ) * m * b ^ (1 / 2 : ℝ) ≤ s := by
  have hm_pos : 0 < m := by linarith
  have hb_pos : 0 < b := by linarith
  have hbrpow_le : b ^ (1 / 2 : ℝ) ≤ b :=
    (Real.rpow_le_rpow_of_exponent_le hb (by norm_num)).trans_eq (Real.rpow_one b)
  have hbrpow_nn : 0 ≤ b ^ (1 / 2 : ℝ) := Real.rpow_nonneg hb_pos.le _
  have hmB_le : m * b ≤ (1 / 2 : ℝ) * m ^ 2 * b := by
    have : 0 ≤ m * b * (m - 2) := mul_nonneg (mul_nonneg hm_pos.le hb_pos.le) (by linarith)
    nlinarith
  have hmain : (1 / 2 : ℝ) * m ^ 2 * b ≤
      4 * (m * s) ^ (2 / 3 : ℝ) * (m * b) ^ (2 / 3 : ℝ) + 4 * (m * s) := by linarith
  by_cases hlin : (1 / 4 : ℝ) * m ^ 2 * b ≤ 4 * (m * s)
  · have h16 : (1 / 16 : ℝ) * m * b ≤ s :=
      le_of_mul_le_mul_left (show m * ((1 / 16 : ℝ) * m * b) ≤ m * s by linarith) hm_pos
    nlinarith
  · push Not at hlin
    have hdom : (1 / 4 : ℝ) * m ^ 2 * b ≤
        4 * (m * s) ^ (2 / 3 : ℝ) * (m * b) ^ (2 / 3 : ℝ) := by linarith
    have hdom_nn : 0 ≤ (1 / 4 : ℝ) * m ^ 2 * b :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg m)) hb_pos.le
    have hcube := pow_le_pow_left₀ hdom_nn hdom 3
    have hc1 : ((m * s) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (m * s) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hm_pos.le hs)]; norm_num
    have hc2 : ((m * b) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (m * b) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hm_pos.le hb_pos.le)]; norm_num
    have hrhs3 : (4 * (m * s) ^ (2 / 3 : ℝ) * (m * b) ^ (2 / 3 : ℝ)) ^ 3 =
        64 * (m * s) ^ 2 * (m * b) ^ 2 := by
      rw [mul_pow, mul_pow, hc1, hc2]; norm_num
    rw [hrhs3] at hcube
    have hBh : (b ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]; norm_num
    have hcancel_pos : 0 < m ^ 4 * b ^ 2 := mul_pos (pow_pos hm_pos 4) (pow_pos hb_pos 2)
    have hsq : ((1 / 64 : ℝ) * m * b ^ (1 / 2 : ℝ)) ^ 2 ≤ s ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hcancel_pos
      rw [mul_pow, mul_pow, hBh]
      linarith
    by_contra hgt; push Not at hgt
    have hlt_sq : s ^ 2 < ((1 / 64 : ℝ) * m * b ^ (1 / 2 : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hgt hs (by decide)
    linarith

open scoped Pointwise

/-- **Elekes–Nathanson–Ruzsa Mixed Sumset Theorem**: for every additively convex finite set
`A : Finset ℝ` and every finite set `B : Finset ℝ`,
$$\frac{1}{256} |A| |B|^{1/2} \le |A + B|.$$ -/
theorem IsAddConvex.mul_rpow_half_le_card_add {A : Finset ℝ} (hA : A.IsAddConvex)
    (B : Finset ℝ) :
    (1 / 256 : ℝ) * (#A : ℝ) * (#B : ℝ) ^ (1 / 2 : ℝ) ≤ (#(A + B) : ℝ) := by
  have hs_nn : (0 : ℝ) ≤ (#(A + B) : ℝ) := Nat.cast_nonneg _
  by_cases hB0 : #B = 0
  · rw [hB0, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
    exact hs_nn
  have hBne : B.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hB0)
  have hB1 : (1 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hBne.card_pos
  have hrpos : 0 ≤ (#B : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hA0 : #A = 0
  · rw [hA0, Nat.cast_zero, mul_zero, zero_mul]
    exact hs_nn
  have hAne : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hA0)
  by_cases hA3 : #A ≤ 3
  · obtain ⟨a₀, ha₀⟩ := hAne
    have hB_le_AB : #B ≤ #(A + B) := by
      rw [← Finset.card_image_of_injective B (add_right_injective a₀)]
      refine Finset.card_le_card fun x hx ↦ ?_
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.add_mem_add ha₀ hb
    have hBrpow_le : (#B : ℝ) ^ (1 / 2 : ℝ) ≤ (#B : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)).trans_eq (Real.rpow_one _)
    have hA_cast : (#A : ℝ) ≤ 3 := by exact_mod_cast hA3
    have hB_cast : (#B : ℝ) ≤ (#(A + B) : ℝ) := by exact_mod_cast hB_le_AB
    nlinarith
  · push Not at hA3
    obtain ⟨f, hf_conv, -, hA_eq⟩ := isAddConvex_iff_exists_strictConvexOn_strictMono.mp hA
    let m : ℕ := #A / 2
    have hm2 : 2 ≤ m := by omega
    have h2m : 2 * m ≤ #A := by omega
    have hn_le : (#A : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (show #A ≤ 4 * m by omega)
    let X : Finset ℝ := (Finset.Icc 1 m).image fun k : ℕ ↦ (k : ℝ)
    have hX_card : #X = m := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
    let P : Finset (ℝ × ℝ) := X ×ˢ (A + B)
    let T : Finset (ℝ × ℝ) := X ×ˢ (-B)
    have hinc_ge : m ^ 2 * #B ≤ convexTranslateIncidences f P T := by
      classical
      rw [convexTranslateIncidences_def]
      let g : ℝ × ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun xab ↦
        ((xab.1, f (xab.1 + xab.2.1) + xab.2.2), (xab.2.1, -xab.2.2))
      have hginj : Function.Injective g := by
        rintro ⟨x₁, a₁, b₁⟩ ⟨x₂, a₂, b₂⟩ hg
        dsimp only [g] at hg
        exact Prod.ext (Prod.mk.inj (Prod.mk.inj hg).1).1
          (Prod.ext (Prod.mk.inj (Prod.mk.inj hg).2).1
            (neg_injective (Prod.mk.inj (Prod.mk.inj hg).2).2))
      have hgsub : (X ×ˢ (X ×ˢ B)).image g ⊆
          (P ×ˢ T).filter fun pu ↦ pu.1 ∈ Real.convexTranslateCurve f pu.2 := by
        intro pu hpu
        obtain ⟨⟨x, a, b⟩, hxab, rfl⟩ := Finset.mem_image.mp hpu
        obtain ⟨hxX, haX, hbB⟩ :=
          (show x ∈ X ∧ a ∈ X ∧ b ∈ B by simpa [Finset.mem_product] using hxab)
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxX
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp haX
        rw [Finset.mem_Icc] at hi hj
        have hij_mem : f ((i : ℝ) + (j : ℝ)) ∈ A := by
          rw [hA_eq]
          exact Finset.mem_image.mpr ⟨i + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by push_cast; rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hxX, Finset.add_mem_add hij_mem hbB⟩,
           Finset.mem_product.mpr ⟨haX, Finset.mem_neg.mpr ⟨b, hbB, rfl⟩⟩⟩, ?_⟩
        simp [g, Real.mem_convexTranslateCurve_iff, sub_neg_eq_add]
      calc m ^ 2 * #B = #(X ×ˢ (X ×ˢ B)) := by
              rw [Finset.card_product, Finset.card_product, hX_card]; ring
        _ = #((X ×ˢ (X ×ˢ B)).image g) := (Finset.card_image_of_injective _ hginj).symm
        _ ≤ _ := Finset.card_le_card hgsub
    have hST := convexTranslateIncidences_le_szemerediTrotter hf_conv P T
    rw [show P.card = m * #(A + B) by rw [Finset.card_product, hX_card],
      show T.card = m * #B by rw [Finset.card_product, hX_card, Finset.card_neg]] at hST
    push_cast at hST
    have hinc_real : (m : ℝ) ^ 2 * (#B : ℝ) ≤ (convexTranslateIncidences f P T : ℝ) := by
      exact_mod_cast hinc_ge
    have hm_step := enr_algebraic_step (by exact_mod_cast hm2) hB1 hs_nn (hinc_real.trans hST)
    nlinarith

/-- **Elekes–Nathanson–Ruzsa Mixed Difference-Set Theorem**: for every additively convex finite set
`A : Finset ℝ` and every finite set `B : Finset ℝ`,
$$\frac{1}{256} |A| |B|^{1/2} \le |A - B|.$$ -/
theorem IsAddConvex.mul_rpow_half_le_card_sub {A : Finset ℝ} (hA : A.IsAddConvex)
    (B : Finset ℝ) :
    (1 / 256 : ℝ) * (#A : ℝ) * (#B : ℝ) ^ (1 / 2 : ℝ) ≤ (#(A - B) : ℝ) := by
  simpa [sub_eq_add_neg, Finset.card_neg] using hA.mul_rpow_half_le_card_add (-B)

private lemma rpow_three_halves_eq_mul_rpow_half (n : ℕ) :
    (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one]

/-- **Elekes–Nathanson–Ruzsa Convex Difference-Set Theorem**: every additively convex finite set
`A : Finset ℝ` satisfies
$$\frac{1}{256} |A|^{3/2} \le |A - A|.$$ -/
theorem IsAddConvex.mul_rpow_three_halves_le_card_sub {A : Finset ℝ} (hA : A.IsAddConvex) :
    (1 / 256 : ℝ) * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (#(A - A) : ℝ) := by
  rw [rpow_three_halves_eq_mul_rpow_half, ← mul_assoc]
  exact hA.mul_rpow_half_le_card_sub A

/-- **Elekes–Nathanson–Ruzsa Convex Sumset Theorem**: every additively convex finite set
`A : Finset ℝ` satisfies
$$\frac{1}{256} |A|^{3/2} \le |A + A|.$$ -/
theorem IsAddConvex.mul_rpow_three_halves_le_card_add {A : Finset ℝ} (hA : A.IsAddConvex) :
    (1 / 256 : ℝ) * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (#(A + A) : ℝ) := by
  rw [rpow_three_halves_eq_mul_rpow_half, ← mul_assoc]
  exact hA.mul_rpow_half_le_card_add A

end ElekesNathansonRuzsa

/-! ### 5. Non-Vacuity and Strict-Convexity Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `f(x) = x ^ 2`: `f` is globally strictly convex and there exist finite
planar sets `P, T` with `#P = 2`, `#T = 2`, and `convexTranslateIncidences f P T = 3`. -/
theorem exists_convexTranslateIncidences_witness :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) ∧
      ∃ P T : Finset (ℝ × ℝ),
        P.card = 2 ∧ T.card = 2 ∧
          convexTranslateIncidences (fun x : ℝ ↦ x ^ 2) P T = 3 := by
  refine ⟨⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩, ?_⟩
  · simp only [smul_eq_mul]
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = a * (a + b) * x ^ 2 + b * (a + b) * y ^ 2 - (a * x + b * y) ^ 2 := by
              rw [hab, mul_one, mul_one]
        _ = a * b * (x - y) ^ 2 := by ring
    linarith [mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))]
  · classical
    let P : Finset (ℝ × ℝ) := {(0, 0), (1, 1)}
    have hne : ((0 : ℝ), (0 : ℝ)) ≠ (1, 1) := fun h ↦ by
      have : (0 : ℝ) = 1 := congrArg Prod.fst h; norm_num at this
    refine ⟨P, P, Finset.card_pair hne, Finset.card_pair hne, ?_⟩
    rw [convexTranslateIncidences_eq_sum_params, Finset.sum_pair hne]
    have h1 : P.filter (fun p ↦ p ∈ Real.convexTranslateCurve (fun x : ℝ ↦ x ^ 2) (0, 0)) =
        P := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Real.mem_convexTranslateCurve_iff, and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> norm_num
    have h2 : P.filter (fun p ↦ p ∈ Real.convexTranslateCurve (fun x : ℝ ↦ x ^ 2) (1, 1)) =
        {(0, 0)} := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Real.mem_convexTranslateCurve_iff]
      refine ⟨?_, fun h ↦ ⟨Or.inl h, by rw [h]; norm_num⟩⟩
      rintro ⟨rfl | rfl, hp⟩
      · rfl
      · norm_num at hp
    rw [h1, h2, Finset.card_pair hne, Finset.card_singleton]

/-- Hypothesis-sharpness counterexample showing `StrictConvexOn` cannot be weakened to `ConvexOn`:
the constant function `f = fun _ : ℝ ↦ 0` satisfies `ConvexOn ℝ Set.univ f` and
`¬ StrictConvexOn ℝ Set.univ f`, refutes `Real.convexTranslateCurve_injective`, and for every
`N ≥ 1` admits `#P = N`, `#T = N` with `convexTranslateIncidences f P T = N ^ 2`. -/
theorem exists_convexOn_counterexample_without_strictConvexOn :
    ∃ f : ℝ → ℝ, ConvexOn ℝ Set.univ f ∧ ¬ StrictConvexOn ℝ Set.univ f ∧
      ¬ Function.Injective (Real.convexTranslateCurve f) ∧
      ∀ N : ℕ, 1 ≤ N →
        ∃ P T : Finset (ℝ × ℝ),
          P.card = N ∧ T.card = N ∧ convexTranslateIncidences f P T = N ^ 2 := by
  refine ⟨fun _ : ℝ ↦ (0 : ℝ), convexOn_const 0 convex_univ, ?_, ?_, ?_⟩
  · intro hsc
    have h := @hsc.2 (0 : ℝ) trivial (1 : ℝ) trivial (by norm_num)
      (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h
  · intro hinj
    have heq : Real.convexTranslateCurve (fun _ : ℝ ↦ (0 : ℝ)) (0, 0) =
        Real.convexTranslateCurve (fun _ : ℝ ↦ (0 : ℝ)) (1, 0) := by ext p; simp
    have : (0 : ℝ) = 1 := congrArg Prod.fst (hinj heq)
    norm_num at this
  · intro N _
    classical
    let emb : ℕ → ℝ × ℝ := fun k ↦ ((k : ℝ), 0)
    have hemb : Function.Injective emb := fun _ _ h ↦ Nat.cast_injective (congrArg Prod.fst h)
    let P : Finset (ℝ × ℝ) := (Finset.range N).image emb
    have hcard : P.card = N := by rw [Finset.card_image_of_injective _ hemb, Finset.card_range]
    refine ⟨P, P, hcard, hcard, ?_⟩
    rw [convexTranslateIncidences_def, Finset.filter_true_of_mem, Finset.card_product, hcard, sq]
    rintro ⟨p, u⟩ hpu
    simp only [Finset.mem_product, P, Finset.mem_image, emb] at hpu
    obtain ⟨⟨i, _, rfl⟩, ⟨j, _, rfl⟩⟩ := hpu
    simp

end Witnesses

end Finset
