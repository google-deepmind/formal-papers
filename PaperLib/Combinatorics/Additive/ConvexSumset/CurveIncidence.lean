module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Continuous
import PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber

/-!
# Shifted-Curve Incidences and the Elekes–Nathanson–Ruzsa Iterated Convex Sumset Theorem

Establishes the Elekes–Nathanson–Ruzsa (2000) lower bounds on iterated sumsets `k • A` and
`k • A.image f` for any strictly convex or strictly concave function `f : ℝ → ℝ` on a real set `I`
and any finite subset `A ⊆ I`, under standard Lean axioms via topological curve-arc drawings and
the Crossing Lemma (`SimpleGraph.ncard_edgeSet_pow_three_le_pairCrossingNumber`).

1. **Fiber bound and shifted-curve single-intersection geometry**: proves the `2`-to-`1` fiber
   bound `#A ≤ 2 * #(A.image f)`, reduces strict concavity to strict convexity by negation,
   extracts a compact interior subinterval `[a_lo, a_hi] ⊆ interior I` on which `f` is continuous
   without differentiability assumptions (`ConvexOn.continuousOn_interior`), and shows via strict
   monotonicity of forward differences `x ↦ f(x + d) - f(x)` that distinct shifted curves
   `y = f(x - u) + v` intersect in at most one point over `I`.
2. **Topological curve-arc incidence graph and inductive step**: builds the consecutive-vertex
   graph of shifted curves `(u, v) ∈ (k • A) ×ˢ (k • A.image f)` on
   `((k + 1) • A) ×ˢ ((k + 1) • A.image f)`, realizes it as a `SimpleGraph.IsGoodDrawing` in `ℂ`
   whose pair-crossing count satisfies `2 * cr_pair ≤ |L|^2`, and derives the inductive step
   `c₀ * (|k A| * |k f(A)|) * |A|^3 ≤ (|(k + 1) A| * |(k + 1) f(A)|)^2`.
3. **Iterated convex sumset bounds and sharpness witnesses**: iterates the step across `k ≥ 1` to
   obtain `c * |A|^{3 - 2^{-(k-1)}} ≤ |k A| * |k f(A)|` and `c * |A|^{3/2 - 2^{-k}} ≤ max(|k A|,
   |k f(A)|)`, specializes to `k = 2` (`|A|^5`) and `k = 8` (`|A|^{383/128}`), and supplies a
   non-vacuity witness on `x ↦ x^2` alongside an arithmetic-progression counterexample on `f = id`
   refuting the `|A|^5` bound without strict convexity or concavity.

## Main declarations

- `Finset.card_le_two_mul_card_image_of_strictConvexOn_or_strictConcaveOn`: `2`-to-`1` fiber bound
  `#A ≤ 2 * #(A.image f)` for strictly convex or strictly concave functions.
- `Finset.exists_const_card_nsmul_mul_card_nsmul_image_step`: Elekes–Nathanson–Ruzsa inductive
  sumset-step inequality `c₀ * (|k A| * |k f(A)|) * |A|^3 ≤ (|(k + 1) A| * |(k + 1) f(A)|)^2`.
- `Finset.exists_const_card_nsmul_mul_card_nsmul_image_ge`,
  `Finset.exists_const_max_card_nsmul_card_nsmul_image_ge`: iterated convex sumset bounds for all
  `k ≥ 1` in product and maximum forms.
- `Finset.exists_const_card_add_sq_mul_card_image_add_sq_ge`,
  `Finset.exists_const_card_eight_nsmul_mul_ge`: canonical specializations at `k = 2` and `k = 8`.
- `Finset.exists_strictConvexOn_sq_sumset_witness`,
  `Finset.card_two_nsmul_image_cast_range_id_le`,
  `Finset.not_exists_const_card_add_sq_mul_card_image_id_add_sq_ge`: non-vacuity and sharpness
  witnesses.

## References

* Michalis Kokkinos, Oliver Roche-Newton, *Growth beyond exponent $3/2$ for convexity and
  iterated sum sets*, arXiv:2609.15265 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Finset

/-! ### 1. Pointwise Negation, 2-to-1 Fiber Bound, and Shifted-Curve Geometry -/

section ConvexGeometry

private lemma nsmul_image_neg (S : Finset ℝ) :
    ∀ m : ℕ, m • S.image Neg.neg = (m • S).image Neg.neg
  | 0 => by rw [zero_nsmul, zero_nsmul, ← singleton_zero, image_singleton, neg_zero]
  | m + 1 => by
    rw [succ_nsmul, succ_nsmul, nsmul_image_neg S m]
    ext z; simp only [mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, by ring⟩

private lemma card_nsmul_image_neg_fun (A : Finset ℝ) (f : ℝ → ℝ) (m : ℕ) :
    #(m • A.image (-f)) = #(m • A.image f) := by
  have himg : A.image (-f) = (A.image f).image Neg.neg := by ext y; simp [Pi.neg_apply]
  rw [himg, nsmul_image_neg, card_image_of_injective _ neg_injective]

private lemma card_le_two_mul_card_image_of_strictConvexOn {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) {A : Finset ℝ} (hA : (↑A : Set ℝ) ⊆ I) :
    #A ≤ 2 * #(A.image f) := by
  have hfib : ∀ b ∈ A.image f, #(A.filter fun a ↦ f a = b) ≤ 2 := by
    intro b _; by_contra hgt
    have h3 : 3 ≤ #(A.filter fun a ↦ f a = b) := by omega
    set S := A.filter fun a ↦ f a = b
    let e := S.orderEmbOfFin rfl
    set x₁ := e ⟨0, by omega⟩; set x₂ := e ⟨1, by omega⟩; set x₃ := e ⟨2, by omega⟩
    have h12 : x₁ < x₂ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have h23 : x₂ < x₃ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hx₁ : x₁ ∈ A ∧ f x₁ = b := mem_filter.mp (orderEmbOfFin_mem S rfl _)
    have hx₂ : x₂ ∈ A ∧ f x₂ = b := mem_filter.mp (orderEmbOfFin_mem S rfl _)
    have hx₃ : x₃ ∈ A ∧ f x₃ = b := mem_filter.mp (orderEmbOfFin_mem S rfl _)
    have hden : 0 < x₃ - x₁ := by linarith
    set t : ℝ := (x₃ - x₂) / (x₃ - x₁)
    have ht0 : 0 < t := div_pos (by linarith) hden
    have ht1 : 0 < 1 - t := by
      have hsub : 1 - t = (x₂ - x₁) / (x₃ - x₁) := by dsimp [t]; field_simp [hden.ne']; ring
      rw [hsub]; exact div_pos (by linarith) hden
    have hcomb : t • x₁ + (1 - t) • x₃ = x₂ := by
      simp only [smul_eq_mul, t]; field_simp [hden.ne']; ring
    have hstrict := hf.2 (hA hx₁.1) (hA hx₃.1) (by linarith) ht0 ht1 (by ring)
    rw [hcomb, hx₁.2, hx₂.2, hx₃.2] at hstrict
    simp only [smul_eq_mul] at hstrict; linarith
  simpa [mul_comm] using card_le_mul_card_image A 2 hfib

/-- **2-to-1 fiber bound for strictly convex or strictly concave functions**: if `f : ℝ → ℝ` is
strictly convex or strictly concave on `I ⊆ ℝ` and `A ⊆ I` is finite, then every value in `f(A)`
has at most two preimages in `A`, whence `#A ≤ 2 * #(A.image f)`. -/
theorem card_le_two_mul_card_image_of_strictConvexOn_or_strictConcaveOn
    {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f)
    {A : Finset ℝ} (hA : (↑A : Set ℝ) ⊆ I) :
    #A ≤ 2 * #(A.image f) := by
  rcases hf with hconv | hconc
  · exact card_le_two_mul_card_image_of_strictConvexOn hconv hA
  · have hneg := card_le_two_mul_card_image_of_strictConvexOn hconc.neg hA
    have hcard : #(A.image (-f)) = #(A.image f) := by simpa using card_nsmul_image_neg_fun A f 1
    rwa [hcard] at hneg

private lemma strictConvexOn_shift_diff_lt {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ I f)
    {x y d : ℝ} (hx : x ∈ I) (hyd : y + d ∈ I) (hxy : x < y) (hd : 0 < d) :
    f (x + d) - f x < f (y + d) - f y := by
  set L : ℝ := y - x + d
  have hL : 0 < L := by dsimp [L]; linarith
  set a : ℝ := (y - x) / L; set b : ℝ := d / L
  have ha : 0 < a := div_pos (by linarith) hL
  have hb : 0 < b := div_pos hd hL
  have hab : a + b = 1 := by dsimp [a, b, L]; field_simp [hL.ne']
  have hba : b + a = 1 := by linarith
  have hne : x ≠ y + d := by linarith
  have hcomb₁ : a • x + b • (y + d) = x + d := by
    simp only [smul_eq_mul, a, b, L]; field_simp [hL.ne']; ring
  have hcomb₂ : b • x + a • (y + d) = y := by
    simp only [smul_eq_mul, a, b, L]; field_simp [hL.ne']; ring
  have h1 := hf.2 hx hyd hne ha hb hab
  have h2 := hf.2 hx hyd hne hb ha hba
  rw [hcomb₁] at h1; rw [hcomb₂] at h2
  simp only [smul_eq_mul] at h1 h2
  have hsum : f (x + d) + f y < (a + b) * f x + (b + a) * f (y + d) := by linarith
  rw [hab, hba, one_mul, one_mul] at hsum; linarith

private lemma eq_of_strictConvexOn_shifted_eq {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ I f)
    {ℓ₁ ℓ₂ : ℝ × ℝ} (hne : ℓ₁ ≠ ℓ₂) {x y : ℝ}
    (hx₁ : x - ℓ₁.1 ∈ I) (hx₂ : x - ℓ₂.1 ∈ I) (hy₁ : y - ℓ₁.1 ∈ I) (hy₂ : y - ℓ₂.1 ∈ I)
    (heqx : f (x - ℓ₁.1) + ℓ₁.2 = f (x - ℓ₂.1) + ℓ₂.2)
    (heqy : f (y - ℓ₁.1) + ℓ₁.2 = f (y - ℓ₂.1) + ℓ₂.2) :
    x = y := by
  have haux : ∀ {z w : ℝ}, z < w → z - ℓ₁.1 ∈ I → z - ℓ₂.1 ∈ I →
      w - ℓ₁.1 ∈ I → w - ℓ₂.1 ∈ I →
      f (z - ℓ₁.1) + ℓ₁.2 = f (z - ℓ₂.1) + ℓ₂.2 →
      f (w - ℓ₁.1) + ℓ₁.2 = f (w - ℓ₂.1) + ℓ₂.2 → False := by
    intro z w hzw hz₁ hz₂ hw₁ hw₂ hz_eq hw_eq
    rcases lt_trichotomy ℓ₁.1 ℓ₂.1 with hu | hu | hu
    · have hlt := strictConvexOn_shift_diff_lt hf hz₂ (by convert hw₁ using 1; ring)
        (by linarith : z - ℓ₂.1 < w - ℓ₂.1) (by linarith : 0 < ℓ₂.1 - ℓ₁.1)
      have hrew₁ : z - ℓ₂.1 + (ℓ₂.1 - ℓ₁.1) = z - ℓ₁.1 := by ring
      have hrew₂ : w - ℓ₂.1 + (ℓ₂.1 - ℓ₁.1) = w - ℓ₁.1 := by ring
      rw [hrew₁, hrew₂] at hlt; linarith
    · rw [hu] at hz_eq; exact hne (Prod.ext hu (by linarith))
    · have hlt := strictConvexOn_shift_diff_lt hf hz₁ (by convert hw₂ using 1; ring)
        (by linarith : z - ℓ₁.1 < w - ℓ₁.1) (by linarith : 0 < ℓ₁.1 - ℓ₂.1)
      have hrew₁ : z - ℓ₁.1 + (ℓ₁.1 - ℓ₂.1) = z - ℓ₂.1 := by ring
      have hrew₂ : w - ℓ₁.1 + (ℓ₁.1 - ℓ₂.1) = w - ℓ₂.1 := by ring
      rw [hrew₁, hrew₂] at hlt; linarith
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact (haux hlt hx₁ hx₂ hy₁ hy₂ heqx heqy).elim
  · exact heq
  · exact (haux hgt hy₁ hy₂ hx₁ hx₂ heqy heqx).elim

end ConvexGeometry

/-! ### 2. Topological Shifted-Curve Incidence Graph and Crossing Bound -/

section CurveIncidenceGraph

private def pairToComplex (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma pairToComplex_injective : Function.Injective pairToComplex := by
  intro p q h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pairToComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add] at hre him
  exact Prod.ext hre him

private lemma continuous_pairToComplex : Continuous pairToComplex := by
  unfold pairToComplex; fun_prop

private def onCurve (f : ℝ → ℝ) (a_lo a_hi : ℝ) (ℓ p : ℝ × ℝ) : Prop :=
  p.1 - ℓ.1 ∈ Set.Icc a_lo a_hi ∧ f (p.1 - ℓ.1) + ℓ.2 = p.2

private lemma fst_injective_onCurve {f : ℝ → ℝ} {a_lo a_hi : ℝ} {ℓ p q : ℝ × ℝ}
    (hp : onCurve f a_lo a_hi ℓ p) (hq : onCurve f a_lo a_hi ℓ q) (h1 : p.1 = q.1) :
    p = q :=
  Prod.ext h1 (by rw [← hp.2, ← hq.2, h1])

private noncomputable def sortedOnCurve (P : Finset (ℝ × ℝ)) (f : ℝ → ℝ) (a_lo a_hi : ℝ)
    (ℓ : ℝ × ℝ) : List (ℝ × ℝ) := by
  classical
  let xs : Finset ℝ := (P.filter fun p ↦ onCurve f a_lo a_hi ℓ p).image Prod.fst
  exact xs.sort.map fun x ↦ (x, f (x - ℓ.1) + ℓ.2)

private lemma sortedOnCurve_spec (P : Finset (ℝ × ℝ)) (f : ℝ → ℝ) (a_lo a_hi : ℝ) (ℓ : ℝ × ℝ) :
    (∀ p, p ∈ sortedOnCurve P f a_lo a_hi ℓ ↔ p ∈ P ∧ onCurve f a_lo a_hi ℓ p) ∧
      (sortedOnCurve P f a_lo a_hi ℓ).length =
        (by classical exact (P.filter fun p ↦ onCurve f a_lo a_hi ℓ p).card) ∧
      (sortedOnCurve P f a_lo a_hi ℓ).Pairwise (fun p q ↦ p.1 < q.1) := by
  classical
  let S : Finset (ℝ × ℝ) := P.filter fun p ↦ onCurve f a_lo a_hi ℓ p
  let xs : Finset ℝ := S.image Prod.fst
  let lift : ℝ → ℝ × ℝ := fun x ↦ (x, f (x - ℓ.1) + ℓ.2)
  have hinj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) := fun p hp q hq h ↦
    fst_injective_onCurve (mem_filter.mp hp).2 (mem_filter.mp hq).2 h
  have hlift_mem : ∀ {x : ℝ}, x ∈ xs → lift x ∈ P ∧ onCurve f a_lo a_hi ℓ (lift x) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hpP, hpC⟩ := mem_filter.mp hp
    have heq : lift p.1 = p := Prod.ext rfl hpC.2
    rw [heq]; exact ⟨hpP, hpC⟩
  have hdef : sortedOnCurve P f a_lo a_hi ℓ = xs.sort.map lift := rfl
  rw [hdef]
  refine ⟨fun p ↦ ?_, ?_, ?_⟩
  · simp only [List.mem_map, mem_sort]
    refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hlift_mem hx, fun ⟨hpP, hpC⟩ ↦
      ⟨p.1, mem_image_of_mem _ (mem_filter.mpr ⟨hpP, hpC⟩), Prod.ext rfl hpC.2⟩⟩
  · rw [List.length_map, length_sort, card_image_of_injOn hinj]
  · rw [List.pairwise_map]; exact xs.sortedLT_sort.pairwise

private noncomputable def consecCurveEdges (P : Finset (ℝ × ℝ)) (f : ℝ → ℝ) (a_lo a_hi : ℝ)
    (ℓ : ℝ × ℝ) : Set (Sym2 {p : ℝ × ℝ // p ∈ P}) :=
  {e | ∃ (i : ℕ) (hi : i + 1 < (sortedOnCurve P f a_lo a_hi ℓ).length),
    let a := (sortedOnCurve P f a_lo a_hi ℓ)[i]'(Nat.lt_of_succ_lt hi)
    let b := (sortedOnCurve P f a_lo a_hi ℓ)[i + 1]'hi
    ∃ (ha : a ∈ P) (hb : b ∈ P), e = s(⟨a, ha⟩, ⟨b, hb⟩)}

private lemma consecCurveEdges_endpoints_mem {P : Finset (ℝ × ℝ)} {f : ℝ → ℝ} {a_lo a_hi : ℝ}
    {ℓ : ℝ × ℝ} {u v : {p : ℝ × ℝ // p ∈ P}}
    (he : s(u, v) ∈ consecCurveEdges P f a_lo a_hi ℓ) :
    onCurve f a_lo a_hi ℓ u.val ∧ onCurve f a_lo a_hi ℓ v.val ∧ u ≠ v ∧
      ∀ w : {p : ℝ × ℝ // p ∈ P}, onCurve f a_lo a_hi ℓ w.val →
        ¬ (min u.val.1 v.val.1 < w.val.1 ∧ w.val.1 < max u.val.1 v.val.1) := by
  obtain ⟨hmem, -, hpw_list⟩ := sortedOnCurve_spec P f a_lo a_hi ℓ
  rcases he with ⟨i, hi, _, _, heq⟩
  set L := sortedOnCurve P f a_lo a_hi ℓ
  set a := L[i]'(Nat.lt_of_succ_lt hi); set b := L[i + 1]'hi
  have haC : onCurve f a_lo a_hi ℓ a := ((hmem a).mp (List.getElem_mem _)).2
  have hbC : onCurve f a_lo a_hi ℓ b := ((hmem b).mp (List.getElem_mem _)).2
  have hpw := List.pairwise_iff_getElem.mp hpw_list
  have hab_lt : a.1 < b.1 := hpw i (i + 1) _ hi (Nat.lt_succ_self i)
  have hab_ne : a ≠ b := fun h ↦ ne_of_lt hab_lt (congrArg Prod.fst h)
  have hno : ∀ w : {p : ℝ × ℝ // p ∈ P}, onCurve f a_lo a_hi ℓ w.val →
      ¬ (a.1 < w.val.1 ∧ w.val.1 < b.1) := by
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
  · have hu1 : u.val = a := congrArg Subtype.val hu
    have hv1 : v.val = b := congrArg Subtype.val hv
    refine ⟨hu1 ▸ haC, hv1 ▸ hbC,
      fun h ↦ hab_ne (hu1.symm.trans ((congrArg Subtype.val h).trans hv1)), fun w hw ↦ ?_⟩
    rw [hu1, hv1, min_eq_left hab_lt.le, max_eq_right hab_lt.le]; exact hno w hw
  · have hu1 : u.val = b := congrArg Subtype.val hu
    have hv1 : v.val = a := congrArg Subtype.val hv
    refine ⟨hu1 ▸ hbC, hv1 ▸ haC,
      fun h ↦ hab_ne (hv1.symm.trans ((congrArg Subtype.val h.symm).trans hu1)), fun w hw ↦ ?_⟩
    rw [hu1, hv1, min_eq_right hab_lt.le, max_eq_left hab_lt.le]; exact hno w hw

private lemma ncard_consecCurveEdges (P : Finset (ℝ × ℝ)) (f : ℝ → ℝ) (a_lo a_hi : ℝ)
    (ℓ : ℝ × ℝ) [DecidablePred fun p : ℝ × ℝ ↦ onCurve f a_lo a_hi ℓ p] :
    (consecCurveEdges P f a_lo a_hi ℓ).ncard =
      (P.filter fun p ↦ onCurve f a_lo a_hi ℓ p).card - 1 := by
  obtain ⟨hmem, hlen, hpw_list⟩ := sortedOnCurve_spec P f a_lo a_hi ℓ
  have hlen' : (sortedOnCurve P f a_lo a_hi ℓ).length =
      (P.filter fun p ↦ onCurve f a_lo a_hi ℓ p).card := by
    rw [hlen]; congr 1; ext p; simp
  rw [← hlen']
  let g : Fin ((sortedOnCurve P f a_lo a_hi ℓ).length - 1) → Sym2 {p : ℝ × ℝ // p ∈ P} := fun i ↦
    let hi : i.val + 1 < (sortedOnCurve P f a_lo a_hi ℓ).length := by omega
    let a := (sortedOnCurve P f a_lo a_hi ℓ)[i.val]'(Nat.lt_of_succ_lt hi)
    let b := (sortedOnCurve P f a_lo a_hi ℓ)[i.val + 1]'hi
    s(⟨a, ((hmem a).mp (List.getElem_mem _)).1⟩, ⟨b, ((hmem b).mp (List.getElem_mem _)).1⟩)
  have hrange : consecCurveEdges P f a_lo a_hi ℓ = Set.range g := by
    ext e; constructor
    · rintro ⟨i, hi, _, _, rfl⟩; exact ⟨⟨i, by omega⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, by omega, _, _, rfl⟩
  have hpw := List.pairwise_iff_getElem.mp hpw_list
  have hginj : Function.Injective g := by
    intro i j hij
    have hi : i.val + 1 < (sortedOnCurve P f a_lo a_hi ℓ).length := by omega
    have hj : j.val + 1 < (sortedOnCurve P f a_lo a_hi ℓ).length := by omega
    have h1 := hpw i.val (i.val + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self _)
    have h2 := hpw j.val (j.val + 1) (Nat.lt_of_succ_lt hj) hj (Nat.lt_succ_self _)
    rcases Sym2.eq_iff.mp hij with ⟨ha, _⟩ | ⟨ha, hb⟩
    · have ha' : (sortedOnCurve P f a_lo a_hi ℓ)[i.val]'(Nat.lt_of_succ_lt hi) =
          (sortedOnCurve P f a_lo a_hi ℓ)[j.val]'(Nat.lt_of_succ_lt hj) := congrArg Subtype.val ha
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact (ne_of_lt (hpw i.val j.val _ _ hlt) (congrArg Prod.fst ha')).elim
      · exact heq
      · exact (ne_of_lt (hpw j.val i.val _ _ hgt) (congrArg Prod.fst ha'.symm)).elim
    · have ha' : (sortedOnCurve P f a_lo a_hi ℓ)[i.val]'(Nat.lt_of_succ_lt hi) =
          (sortedOnCurve P f a_lo a_hi ℓ)[j.val + 1]'hj := congrArg Subtype.val ha
      have hb' : (sortedOnCurve P f a_lo a_hi ℓ)[i.val + 1]'hi =
          (sortedOnCurve P f a_lo a_hi ℓ)[j.val]'(Nat.lt_of_succ_lt hj) := congrArg Subtype.val hb
      rw [ha', hb'] at h1; exact (lt_asymm h1 h2).elim
  rw [hrange, Set.ncard_range_of_injective hginj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma eq_curve_of_onCurve {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ I f)
    {a_lo a_hi : ℝ} (hsub : Set.Icc a_lo a_hi ⊆ I)
    {ℓ₁ ℓ₂ p q : ℝ × ℝ} (hp₁ : onCurve f a_lo a_hi ℓ₁ p) (hq₁ : onCurve f a_lo a_hi ℓ₁ q)
    (hp₂ : onCurve f a_lo a_hi ℓ₂ p) (hq₂ : onCurve f a_lo a_hi ℓ₂ q) (hpq : p ≠ q) :
    ℓ₁ = ℓ₂ := by
  by_contra hne
  have hx : p.1 = q.1 := eq_of_strictConvexOn_shifted_eq hf hne
    (hsub hp₁.1) (hsub hp₂.1) (hsub hq₁.1) (hsub hq₂.1)
    (hp₁.2.trans hp₂.2.symm) (hq₁.2.trans hq₂.2.symm)
  exact hpq (fst_injective_onCurve hp₁ hq₁ hx)

private lemma consecCurveEdges_disjoint {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ I f)
    {a_lo a_hi : ℝ} (hsub : Set.Icc a_lo a_hi ⊆ I) {P : Finset (ℝ × ℝ)}
    {ℓ₁ ℓ₂ : ℝ × ℝ} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (consecCurveEdges P f a_lo a_hi ℓ₁) (consecCurveEdges P f a_lo a_hi ℓ₂) := by
  rw [Set.disjoint_left]; intro e he₁ he₂
  induction e using Sym2.ind with | _ u v =>
  obtain ⟨hu₁, hv₁, huv, -⟩ := consecCurveEdges_endpoints_mem he₁
  obtain ⟨hu₂, hv₂, -, -⟩ := consecCurveEdges_endpoints_mem he₂
  exact hne (eq_curve_of_onCurve hf hsub hu₁ hv₁ hu₂ hv₂ (fun h ↦ huv (Subtype.ext h)))

private noncomputable def curveIncidenceGraph (P L : Finset (ℝ × ℝ)) (f : ℝ → ℝ)
    (a_lo a_hi : ℝ) : SimpleGraph {p : ℝ × ℝ // p ∈ P} where
  Adj u v := ∃ ℓ ∈ L, s(u, v) ∈ consecCurveEdges P f a_lo a_hi ℓ
  symm := ⟨fun _ _ ⟨ℓ, hℓ, he⟩ ↦ ⟨ℓ, hℓ, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨_, _, he⟩ ↦ (consecCurveEdges_endpoints_mem he).2.2.1 rfl⟩

private lemma curveIncidenceGraph_edgeSet_ncard {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) {a_lo a_hi : ℝ} (hsub : Set.Icc a_lo a_hi ⊆ I)
    (P L : Finset (ℝ × ℝ)) :
    (curveIncidenceGraph P L f a_lo a_hi).edgeSet.ncard =
      ∑ ℓ ∈ L, (consecCurveEdges P f a_lo a_hi ℓ).ncard := by
  classical
  rw [show (curveIncidenceGraph P L f a_lo a_hi).edgeSet =
      ⋃ ℓ ∈ (L : Set (ℝ × ℝ)), consecCurveEdges P f a_lo a_hi ℓ by
    ext e; induction e using Sym2.ind with | _ u v => simp [curveIncidenceGraph]]
  have hdisj : (L : Set (ℝ × ℝ)).PairwiseDisjoint (consecCurveEdges P f a_lo a_hi) :=
    fun _ _ _ _ hne ↦ consecCurveEdges_disjoint hf hsub hne
  have hfin : ∀ ℓ ∈ L, (consecCurveEdges P f a_lo a_hi ℓ).Finite := fun _ _ ↦ Set.toFinite _
  induction L using Finset.induction_on with
  | empty => simp
  | @insert ℓ L' hnot ih =>
    rw [coe_insert, Set.biUnion_insert, sum_insert hnot]
    have hdisj_ins : Disjoint (consecCurveEdges P f a_lo a_hi ℓ)
        (⋃ ℓ' ∈ (L' : Set (ℝ × ℝ)), consecCurveEdges P f a_lo a_hi ℓ') :=
      Set.disjoint_iUnion₂_right.mpr fun ℓ' hℓ' ↦ hdisj (mem_insert_self ℓ L')
        (mem_insert_of_mem hℓ') (fun h ↦ hnot (h ▸ hℓ'))
    rw [Set.ncard_union_eq hdisj_ins (hfin ℓ (mem_insert_self _ _))
      (Set.Finite.biUnion (finite_toSet L') fun ℓ' hℓ' ↦ hfin ℓ' (mem_insert_of_mem hℓ'))]
    rw [ih (hdisj.subset (coe_subset.mpr (subset_insert _ _)))
      (fun ℓ' hℓ' ↦ hfin ℓ' (mem_insert_of_mem hℓ'))]

private lemma curveCoord_sub_mem_Icc {a_lo a_hi : ℝ} {ℓ p q : ℝ × ℝ} {f : ℝ → ℝ}
    (hp : onCurve f a_lo a_hi ℓ p) (hq : onCurve f a_lo a_hi ℓ q) (s : unitInterval) :
    ((1 - (s : ℝ)) * p.1 + (s : ℝ) * q.1) - ℓ.1 ∈ Set.Icc a_lo a_hi := by
  have hs0 : 0 ≤ (s : ℝ) := s.property.1; have hs1 : (s : ℝ) ≤ 1 := s.property.2
  exact ⟨by nlinarith [hp.1.1, hq.1.1], by nlinarith [hp.1.2, hq.1.2]⟩

private noncomputable def curveArc {f : ℝ → ℝ} {a_lo a_hi : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a_lo a_hi)) {ℓ p q : ℝ × ℝ}
    (hp : onCurve f a_lo a_hi ℓ p) (hq : onCurve f a_lo a_hi ℓ q) :
    _root_.Path (pairToComplex p) (pairToComplex q) where
  toFun s :=
    let x := (1 - (s : ℝ)) * p.1 + (s : ℝ) * q.1
    pairToComplex (x, f (x - ℓ.1) + ℓ.2)
  continuous_toFun := by
    have hx : Continuous (fun s : unitInterval ↦ (1 - (s : ℝ)) * p.1 + (s : ℝ) * q.1) := by
      fun_prop
    have hshift : Continuous
        (fun s : unitInterval ↦ ((1 - (s : ℝ)) * p.1 + (s : ℝ) * q.1) - ℓ.1) :=
      hx.sub continuous_const
    have hfy : Continuous (fun s : unitInterval ↦
        f (((1 - (s : ℝ)) * p.1 + (s : ℝ) * q.1) - ℓ.1) + ℓ.2) :=
      (hf_cont.comp_continuous hshift (curveCoord_sub_mem_Icc hp hq)).add continuous_const
    exact continuous_pairToComplex.comp (hx.prodMk hfy)
  source' := by
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    simp only [h0, sub_zero, one_mul, zero_mul, add_zero, hp.2, Prod.mk.eta]
  target' := by
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    simp only [h1, sub_self, zero_mul, one_mul, zero_add, hq.2, Prod.mk.eta]

private lemma curveArc_injective {f : ℝ → ℝ} {a_lo a_hi : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a_lo a_hi)) {ℓ p q : ℝ × ℝ}
    (hp : onCurve f a_lo a_hi ℓ p) (hq : onCurve f a_lo a_hi ℓ q) (hpq : p ≠ q) :
    Function.Injective (curveArc hf_cont hp hq) := by
  have hpq1 : p.1 ≠ q.1 := fun h ↦ hpq (fst_injective_onCurve hp hq h)
  intro s t hst
  have h1 := congrArg Prod.fst (pairToComplex_injective hst)
  dsimp only at h1
  have hmul : ((s : ℝ) - (t : ℝ)) * (q.1 - p.1) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hst' | hqp
  · exact Subtype.ext (sub_eq_zero.mp hst')
  · exact (hpq1 (sub_eq_zero.mp hqp).symm).elim

private lemma curveArc_range_swap {f : ℝ → ℝ} {a_lo a_hi : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a_lo a_hi)) {ℓ₁ ℓ₂ p q : ℝ × ℝ}
    (hℓ : ℓ₁ = ℓ₂) (hp₁ : onCurve f a_lo a_hi ℓ₁ p) (hq₁ : onCurve f a_lo a_hi ℓ₁ q)
    (hq₂ : onCurve f a_lo a_hi ℓ₂ q) (hp₂ : onCurve f a_lo a_hi ℓ₂ p) :
    Set.range (curveArc hf_cont hq₂ hp₂) = Set.range (curveArc hf_cont hp₁ hq₁) := by
  subst hℓ
  have hsymm : curveArc hf_cont hq₂ hp₂ = (curveArc hf_cont hp₁ hq₁).symm := by
    ext s
    change pairToComplex ((1 - (s : ℝ)) * q.1 + (s : ℝ) * p.1,
        f (((1 - (s : ℝ)) * q.1 + (s : ℝ) * p.1) - ℓ₁.1) + ℓ₁.2) =
      pairToComplex ((1 - (unitInterval.symm s : ℝ)) * p.1 + (unitInterval.symm s : ℝ) * q.1,
        f (((1 - (unitInterval.symm s : ℝ)) * p.1 + (unitInterval.symm s : ℝ) * q.1) - ℓ₁.1) +
          ℓ₁.2)
    rw [unitInterval.coe_symm_eq]
    have harg : (1 - (s : ℝ)) * q.1 + (s : ℝ) * p.1 - ℓ₁.1 =
        (1 - (1 - (s : ℝ))) * p.1 + (1 - (s : ℝ)) * q.1 - ℓ₁.1 := by ring
    congr 1; exact Prod.ext (by ring) (by rw [harg])
  rw [hsymm, _root_.Path.symm_range]

private lemma mem_curveArc_image_Ioo {f : ℝ → ℝ} {a_lo a_hi : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a_lo a_hi)) {ℓ p q : ℝ × ℝ}
    (hp : onCurve f a_lo a_hi ℓ p) (hq : onCurve f a_lo a_hi ℓ q) (hpq : p ≠ q)
    {z : ℂ} (hz : z ∈ curveArc hf_cont hp hq '' Set.Ioo (0 : unitInterval) 1) :
    ∃ w : ℝ × ℝ, z = pairToComplex w ∧ onCurve f a_lo a_hi ℓ w ∧
      min p.1 q.1 < w.1 ∧ w.1 < max p.1 q.1 := by
  rcases hz with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  have hs0' : (0 : ℝ) < (s : ℝ) := hs0; have hs1' : (s : ℝ) < 1 := hs1
  set x : ℝ := (1 - (s : ℝ)) * p.1 + (s : ℝ) * q.1
  refine ⟨(x, f (x - ℓ.1) + ℓ.2), rfl, ⟨curveCoord_sub_mem_Icc hp hq s, rfl⟩, ?_⟩
  have hpq1 : p.1 ≠ q.1 := fun h ↦ hpq (fst_injective_onCurve hp hq h)
  rcases lt_or_gt_of_ne hpq1 with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact ⟨by dsimp [x]; nlinarith, by dsimp [x]; nlinarith⟩
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]
    exact ⟨by dsimp [x]; nlinarith, by dsimp [x]; nlinarith⟩

private lemma disjoint_curveArc_same_curve {P : Finset (ℝ × ℝ)} {f : ℝ → ℝ} {a_lo a_hi : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a_lo a_hi)) {ℓ : ℝ × ℝ}
    {u₁ v₁ u₂ v₂ : {p : ℝ × ℝ // p ∈ P}}
    (he₁ : s(u₁, v₁) ∈ consecCurveEdges P f a_lo a_hi ℓ)
    (he₂ : s(u₂, v₂) ∈ consecCurveEdges P f a_lo a_hi ℓ)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    {hu₁ : onCurve f a_lo a_hi ℓ u₁.val} {hv₁ : onCurve f a_lo a_hi ℓ v₁.val}
    {hu₂ : onCurve f a_lo a_hi ℓ u₂.val} {hv₂ : onCurve f a_lo a_hi ℓ v₂.val} :
    Disjoint (curveArc hf_cont hu₁ hv₁ '' Set.Ioo (0 : unitInterval) 1)
      (curveArc hf_cont hu₂ hv₂ '' Set.Ioo (0 : unitInterval) 1) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  obtain ⟨_, -, huv₁, hno₁⟩ := consecCurveEdges_endpoints_mem he₁
  obtain ⟨_, -, huv₂, hno₂⟩ := consecCurveEdges_endpoints_mem he₂
  obtain ⟨w₁, hw₁z, _, hm₁⟩ :=
    mem_curveArc_image_Ioo hf_cont hu₁ hv₁ (fun h ↦ huv₁ (Subtype.ext h)) hz₁
  obtain ⟨w₂, hw₂z, _, hm₂⟩ :=
    mem_curveArc_image_Ioo hf_cont hu₂ hv₂ (fun h ↦ huv₂ (Subtype.ext h)) hz₂
  have hw_eq : w₁ = w₂ := pairToComplex_injective (hw₁z.symm.trans hw₂z)
  rw [← hw_eq] at hm₂
  set a₁ := min u₁.val.1 v₁.val.1; set b₁ := max u₁.val.1 v₁.val.1
  set a₂ := min u₂.val.1 v₂.val.1; set b₂ := max u₂.val.1 v₂.val.1
  have ha_eq : a₁ = a₂ := by
    have hnot : ∀ {x y : {p : ℝ × ℝ // p ∈ P}},
        (∀ w : {p : ℝ × ℝ // p ∈ P}, onCurve f a_lo a_hi ℓ w.val →
          ¬ (min x.val.1 y.val.1 < w.val.1 ∧ w.val.1 < max x.val.1 y.val.1)) →
        ∀ {p q : {p : ℝ × ℝ // p ∈ P}}, onCurve f a_lo a_hi ℓ p.val → onCurve f a_lo a_hi ℓ q.val →
          min x.val.1 y.val.1 < min p.val.1 q.val.1 →
              min p.val.1 q.val.1 < max x.val.1 y.val.1 → False :=
      fun hno p q hp hq h1 h2 ↦ by
        rcases le_total p.val.1 q.val.1 with h | h
        · rw [min_eq_left h] at h1 h2; exact hno p hp ⟨h1, h2⟩
        · rw [min_eq_right h] at h1 h2; exact hno q hq ⟨h1, h2⟩
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · exact (hnot hno₁ hu₂ hv₂ hlt (lt_trans hm₂.1 hm₁.2)).elim
    · exact heq
    · exact (hnot hno₂ hu₁ hv₁ hgt (lt_trans hm₁.1 hm₂.2)).elim
  have hb_eq : b₁ = b₂ := by
    have hnot : ∀ {x y : {p : ℝ × ℝ // p ∈ P}},
        (∀ w : {p : ℝ × ℝ // p ∈ P}, onCurve f a_lo a_hi ℓ w.val →
          ¬ (min x.val.1 y.val.1 < w.val.1 ∧ w.val.1 < max x.val.1 y.val.1)) →
        ∀ {p q : {p : ℝ × ℝ // p ∈ P}}, onCurve f a_lo a_hi ℓ p.val → onCurve f a_lo a_hi ℓ q.val →
          min x.val.1 y.val.1 < max p.val.1 q.val.1 →
              max p.val.1 q.val.1 < max x.val.1 y.val.1 → False :=
      fun hno p q hp hq h1 h2 ↦ by
        rcases le_total p.val.1 q.val.1 with h | h
        · rw [max_eq_right h] at h1 h2; exact hno q hq ⟨h1, h2⟩
        · rw [max_eq_left h] at h1 h2; exact hno p hp ⟨h1, h2⟩
    rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
    · exact (hnot hno₂ hu₁ hv₁ (lt_trans hm₂.1 hm₁.2) hlt).elim
    · exact heq
    · exact (hnot hno₁ hu₂ hv₂ (lt_trans hm₁.1 hm₂.2) hgt).elim
  have hmk : ∀ {x y : {p : ℝ × ℝ // p ∈ P}},
      onCurve f a_lo a_hi ℓ x.val → onCurve f a_lo a_hi ℓ y.val → x.val.1 = y.val.1 → x = y :=
    fun hx hy h ↦ Subtype.ext (fst_injective_onCurve hx hy h)
  rcases le_total u₁.val.1 v₁.val.1 with h1 | h1 <;>
    rcases le_total u₂.val.1 v₂.val.1 with h2 | h2
  · exact hne (Sym2.eq_iff.mpr (Or.inl
      ⟨hmk hu₁ hu₂ (by simpa [a₁, a₂, min_eq_left h1, min_eq_left h2] using ha_eq),
       hmk hv₁ hv₂ (by simpa [b₁, b₂, max_eq_right h1, max_eq_right h2] using hb_eq)⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inr
      ⟨hmk hu₁ hv₂ (by simpa [a₁, a₂, min_eq_left h1, min_eq_right h2] using ha_eq),
       hmk hv₁ hu₂ (by simpa [b₁, b₂, max_eq_right h1, max_eq_left h2] using hb_eq)⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inr
      ⟨hmk hu₁ hv₂ (by simpa [b₁, b₂, max_eq_left h1, max_eq_right h2] using hb_eq),
       hmk hv₁ hu₂ (by simpa [a₁, a₂, min_eq_right h1, min_eq_left h2] using ha_eq)⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inl
      ⟨hmk hu₁ hu₂ (by simpa [b₁, b₂, max_eq_left h1, max_eq_left h2] using hb_eq),
       hmk hv₁ hv₂ (by simpa [a₁, a₂, min_eq_right h1, min_eq_right h2] using ha_eq)⟩))

private noncomputable def edgeCurve (P L : Finset (ℝ × ℝ)) (f : ℝ → ℝ) (a_lo a_hi : ℝ)
    (e : Sym2 {p : ℝ × ℝ // p ∈ P}) : ℝ × ℝ := by
  classical
  exact if h : ∃ ℓ ∈ L, e ∈ consecCurveEdges P f a_lo a_hi ℓ then Classical.choose h else (0, 0)

private lemma edgeCurve_spec {P L : Finset (ℝ × ℝ)} {f : ℝ → ℝ} {a_lo a_hi : ℝ}
    {u v : {p : ℝ × ℝ // p ∈ P}} (h : (curveIncidenceGraph P L f a_lo a_hi).Adj u v) :
    edgeCurve P L f a_lo a_hi s(u, v) ∈ L ∧
      s(u, v) ∈ consecCurveEdges P f a_lo a_hi (edgeCurve P L f a_lo a_hi s(u, v)) := by
  classical
  have hex : ∃ ℓ ∈ L, s(u, v) ∈ consecCurveEdges P f a_lo a_hi ℓ := h
  simp only [edgeCurve, hex, ↓reduceDIte]; exact Classical.choose_spec hex

private noncomputable def curveEdgeDrawing {P L : Finset (ℝ × ℝ)} {f : ℝ → ℝ} {a_lo a_hi : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a_lo a_hi))
    {u v : {p : ℝ × ℝ // p ∈ P}} (h : (curveIncidenceGraph P L f a_lo a_hi).Adj u v) :
    _root_.Path (pairToComplex u.val) (pairToComplex v.val) :=
  curveArc hf_cont (consecCurveEdges_endpoints_mem (edgeCurve_spec h).2).1
    (consecCurveEdges_endpoints_mem (edgeCurve_spec h).2).2.1

private lemma disjoint_curveEdgeDrawing_of_edgeCurve_eq {P L : Finset (ℝ × ℝ)} {f : ℝ → ℝ}
    {a_lo a_hi : ℝ} (hf_cont : ContinuousOn f (Set.Icc a_lo a_hi))
    {u₁ v₁ u₂ v₂ : {p : ℝ × ℝ // p ∈ P}}
    (h₁ : (curveIncidenceGraph P L f a_lo a_hi).Adj u₁ v₁)
    (h₂ : (curveIncidenceGraph P L f a_lo a_hi).Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (heq : edgeCurve P L f a_lo a_hi s(u₁, v₁) = edgeCurve P L f a_lo a_hi s(u₂, v₂)) :
    Disjoint (curveEdgeDrawing hf_cont h₁ '' Set.Ioo (0 : unitInterval) 1)
      (curveEdgeDrawing hf_cont h₂ '' Set.Ioo (0 : unitInterval) 1) := by
  have aux : ∀ {ℓ₁ ℓ₂ : ℝ × ℝ} (hℓ : ℓ₁ = ℓ₂)
      (he₁ : s(u₁, v₁) ∈ consecCurveEdges P f a_lo a_hi ℓ₁)
      (he₂ : s(u₂, v₂) ∈ consecCurveEdges P f a_lo a_hi ℓ₂)
      (hu₁ : onCurve f a_lo a_hi ℓ₁ u₁.val) (hv₁ : onCurve f a_lo a_hi ℓ₁ v₁.val)
      (hu₂ : onCurve f a_lo a_hi ℓ₂ u₂.val) (hv₂ : onCurve f a_lo a_hi ℓ₂ v₂.val),
      Disjoint (curveArc hf_cont hu₁ hv₁ '' Set.Ioo (0 : unitInterval) 1)
        (curveArc hf_cont hu₂ hv₂ '' Set.Ioo (0 : unitInterval) 1) := by
    rintro ℓ₁ _ rfl he₁ he₂ hu₁ hv₁ hu₂ hv₂
    exact disjoint_curveArc_same_curve hf_cont he₁ he₂ hne
  exact aux heq (edgeCurve_spec h₁).2 (edgeCurve_spec h₂).2 _ _ _ _

private lemma isGoodDrawing_curveIncidenceGraph {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) {a_lo a_hi : ℝ} (hsub : Set.Icc a_lo a_hi ⊆ I)
    (hf_cont : ContinuousOn f (Set.Icc a_lo a_hi)) (P L : Finset (ℝ × ℝ)) :
    (curveIncidenceGraph P L f a_lo a_hi).IsGoodDrawing (fun p ↦ pairToComplex p.val)
      (fun _ _ h ↦ curveEdgeDrawing hf_cont h) := by
  have hν : Function.Injective (fun p : {p : ℝ × ℝ // p ∈ P} ↦ pairToComplex p.val) :=
    pairToComplex_injective.comp Subtype.val_injective
  refine ⟨hν, ?_, ?_, ?_, ?_⟩
  · intro u v h
    exact curveArc_injective hf_cont _ _
      (fun heq ↦ (curveIncidenceGraph P L f a_lo a_hi).ne_of_adj h (Subtype.ext heq))
  · intro u v h
    exact curveArc_range_swap hf_cont (congrArg (edgeCurve P L f a_lo a_hi) Sym2.eq_swap) _ _ _ _
  · intro u v h w hmem
    have he := (edgeCurve_spec h).2
    obtain ⟨hu, hv, huv, hno⟩ := consecCurveEdges_endpoints_mem he
    obtain ⟨w', hw'z, hw'C, hbw⟩ :=
      mem_curveArc_image_Ioo hf_cont hu hv (fun heq ↦ huv (Subtype.ext heq)) hmem
    have hweq : w.val = w' := pairToComplex_injective hw'z
    exact hno w (hweq ▸ hw'C) (hweq ▸ hbw)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne ⟨w, hw₁, hw₂⟩
    by_cases heq_ℓ : edgeCurve P L f a_lo a_hi s(u₁, v₁) = edgeCurve P L f a_lo a_hi s(u₂, v₂)
    · exact disjoint_curveEdgeDrawing_of_edgeCurve_eq hf_cont h₁ h₂ hne heq_ℓ
    · rw [Set.disjoint_left]; intro z hz₁ hz₂
      have he₁ := (edgeCurve_spec h₁).2; have he₂ := (edgeCurve_spec h₂).2
      obtain ⟨hu₁, hv₁, huv₁, -⟩ := consecCurveEdges_endpoints_mem he₁
      obtain ⟨hu₂, hv₂, huv₂, -⟩ := consecCurveEdges_endpoints_mem he₂
      obtain ⟨x₁, hx₁z, hx₁C, hbx₁⟩ :=
        mem_curveArc_image_Ioo hf_cont hu₁ hv₁ (fun h ↦ huv₁ (Subtype.ext h)) hz₁
      obtain ⟨x₂, hx₂z, hx₂C, -⟩ :=
        mem_curveArc_image_Ioo hf_cont hu₂ hv₂ (fun h ↦ huv₂ (Subtype.ext h)) hz₂
      have hxx : x₁ = x₂ := pairToComplex_injective (hx₁z.symm.trans hx₂z)
      have hwℓ₁ : onCurve f a_lo a_hi (edgeCurve P L f a_lo a_hi s(u₁, v₁)) w.val := by
        rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> assumption
      have hwℓ₂ : onCurve f a_lo a_hi (edgeCurve P L f a_lo a_hi s(u₂, v₂)) w.val := by
        rcases Sym2.mem_iff.mp hw₂ with rfl | rfl <;> assumption
      have hxw : x₁ ≠ w.val := by
        intro heq
        rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
        · have : min x₁.1 v₁.val.1 < x₁.1 ∧ x₁.1 < max x₁.1 v₁.val.1 := heq ▸ hbx₁
          rcases le_total x₁.1 v₁.val.1 with hle | hle
          · rw [min_eq_left hle] at this; exact lt_irrefl _ this.1
          · rw [max_eq_left hle] at this; exact lt_irrefl _ this.2
        · have : min u₁.val.1 x₁.1 < x₁.1 ∧ x₁.1 < max u₁.val.1 x₁.1 := heq ▸ hbx₁
          rcases le_total u₁.val.1 x₁.1 with hle | hle
          · rw [max_eq_right hle] at this; exact lt_irrefl _ this.2
          · rw [min_eq_right hle] at this; exact lt_irrefl _ this.1
      exact heq_ℓ (eq_curve_of_onCurve hf hsub hx₁C hwℓ₁ (hxx ▸ hx₂C) hwℓ₂ hxw)

private lemma eq_edges_of_same_crossing_curves {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) {a_lo a_hi : ℝ} (hsub : Set.Icc a_lo a_hi ⊆ I)
    (hf_cont : ContinuousOn f (Set.Icc a_lo a_hi)) {P L : Finset (ℝ × ℝ)}
    {p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : {p : ℝ × ℝ // p ∈ P}} {w₁ w₂ : ℂ}
    (hpq₁ : (curveIncidenceGraph P L f a_lo a_hi).Adj p₁ q₁)
    (hrs₁ : (curveIncidenceGraph P L f a_lo a_hi).Adj r₁ s₁)
    (hpq₂ : (curveIncidenceGraph P L f a_lo a_hi).Adj p₂ q₂)
    (hrs₂ : (curveIncidenceGraph P L f a_lo a_hi).Adj r₂ s₂)
    (hneℓ : edgeCurve P L f a_lo a_hi s(p₁, q₁) ≠ edgeCurve P L f a_lo a_hi s(r₁, s₁))
    (h1 : edgeCurve P L f a_lo a_hi s(p₁, q₁) = edgeCurve P L f a_lo a_hi s(p₂, q₂))
    (h2 : edgeCurve P L f a_lo a_hi s(r₁, s₁) = edgeCurve P L f a_lo a_hi s(r₂, s₂))
    (hw₁p : w₁ ∈ curveEdgeDrawing hf_cont hpq₁ '' Set.Ioo (0 : unitInterval) 1)
    (hw₁r : w₁ ∈ curveEdgeDrawing hf_cont hrs₁ '' Set.Ioo (0 : unitInterval) 1)
    (hw₂p : w₂ ∈ curveEdgeDrawing hf_cont hpq₂ '' Set.Ioo (0 : unitInterval) 1)
    (hw₂r : w₂ ∈ curveEdgeDrawing hf_cont hrs₂ '' Set.Ioo (0 : unitInterval) 1) :
    s(p₁, q₁) = s(p₂, q₂) ∧ s(r₁, s₁) = s(r₂, s₂) := by
  let G := curveIncidenceGraph P L f a_lo a_hi
  obtain ⟨x₁, hx₁w, hx₁C, -⟩ := mem_curveArc_image_Ioo hf_cont _ _
    (fun h ↦ G.ne_of_adj hpq₁ (Subtype.ext h)) hw₁p
  obtain ⟨y₁, hy₁w, hy₁C, -⟩ := mem_curveArc_image_Ioo hf_cont _ _
    (fun h ↦ G.ne_of_adj hrs₁ (Subtype.ext h)) hw₁r
  obtain ⟨x₂, hx₂w, hx₂C, -⟩ := mem_curveArc_image_Ioo hf_cont _ _
    (fun h ↦ G.ne_of_adj hpq₂ (Subtype.ext h)) hw₂p
  obtain ⟨y₂, hy₂w, hy₂C, -⟩ := mem_curveArc_image_Ioo hf_cont _ _
    (fun h ↦ G.ne_of_adj hrs₂ (Subtype.ext h)) hw₂r
  rw [← h1] at hx₂C; rw [← h2] at hy₂C
  have hxy₁ : x₁ = y₁ := pairToComplex_injective (hx₁w.symm.trans hy₁w)
  have hxy₂ : x₂ = y₂ := pairToComplex_injective (hx₂w.symm.trans hy₂w)
  have hx_eq : x₁ = x₂ := by
    by_contra hne_x
    exact hneℓ (eq_curve_of_onCurve hf hsub hx₁C hx₂C (hxy₁ ▸ hy₁C) (hxy₂ ▸ hy₂C) hne_x)
  have hw_eq : w₁ = w₂ := hx₁w.trans ((congrArg pairToComplex hx_eq).trans hx₂w.symm)
  refine ⟨?_, ?_⟩
  · by_contra hne_e
    exact Set.disjoint_left.mp
      (disjoint_curveEdgeDrawing_of_edgeCurve_eq hf_cont hpq₁ hpq₂ hne_e h1) hw₁p (hw_eq ▸ hw₂p)
  · by_contra hne_e
    exact Set.disjoint_left.mp
      (disjoint_curveEdgeDrawing_of_edgeCurve_eq hf_cont hrs₁ hrs₂ hne_e h2) hw₁r (hw_eq ▸ hw₂r)

private lemma pairCrossingCount_curveIncidenceGraph_le {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) {a_lo a_hi : ℝ} (hsub : Set.Icc a_lo a_hi ⊆ I)
    (hf_cont : ContinuousOn f (Set.Icc a_lo a_hi)) (P L : Finset (ℝ × ℝ)) :
    2 * (curveIncidenceGraph P L f a_lo a_hi).pairCrossingCount (fun p ↦ pairToComplex p.val)
      (fun _ _ h ↦ curveEdgeDrawing hf_cont h) ≤ #L ^ 2 := by
  classical
  set G := curveIncidenceGraph P L f a_lo a_hi
  set ν : {p : ℝ × ℝ // p ∈ P} → ℂ := fun p ↦ pairToComplex p.val
  set γ : ∀ ⦃u v : {p : ℝ × ℝ // p ∈ P}⦄, G.Adj u v → _root_.Path (ν u) (ν v) :=
    fun _ _ h ↦ curveEdgeDrawing hf_cont h
  let ec := edgeCurve P L f a_lo a_hi
  set C : Set (Sym2 (Sym2 {p : ℝ × ℝ // p ∈ P})) := {q | G.EdgePairCrosses ν γ q}
  set target : Finset (Sym2 (ℝ × ℝ)) := L.offDiag.image fun p ↦ s(p.1, p.2)
  have hmap_mem : ∀ q ∈ C, Sym2.map ec q ∈ (target : Set (Sym2 (ℝ × ℝ))) := by
    rintro q ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, z, hz₁, hz₂⟩
    have hℓ_ne : ec s(u₁, v₁) ≠ ec s(u₂, v₂) := fun heq ↦ Set.disjoint_left.mp
      (disjoint_curveEdgeDrawing_of_edgeCurve_eq hf_cont h₁ h₂ hne heq) hz₁ hz₂
    simp only [target, mem_coe, mem_image, mem_offDiag, Sym2.map_mk]
    exact ⟨(ec s(u₁, v₁), ec s(u₂, v₂)),
      ⟨(edgeCurve_spec h₁).1, (edgeCurve_spec h₂).1, hℓ_ne⟩, rfl⟩
  have hmap_inj : Set.InjOn (Sym2.map ec) C := by
    rintro _ ⟨a₁, b₁, c₁, d₁, hab₁, hcd₁, rfl, hne₁, z₁, hz₁a, hz₁c⟩
      _ ⟨a₂, b₂, c₂, d₂, hab₂, hcd₂, rfl, _, z₂, hz₂a, hz₂c⟩ heq
    have hne_ℓ₁ : ec s(a₁, b₁) ≠ ec s(c₁, d₁) := fun h ↦ Set.disjoint_left.mp
      (disjoint_curveEdgeDrawing_of_edgeCurve_eq hf_cont hab₁ hcd₁ hne₁ h) hz₁a hz₁c
    simp only [Sym2.map_mk] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨he₁, he₂⟩ := eq_edges_of_same_crossing_curves hf hsub hf_cont
        hab₁ hcd₁ hab₂ hcd₂ hne_ℓ₁ h1 h2 hz₁a hz₁c hz₂a hz₂c
      rw [he₁, he₂]
    · obtain ⟨he₁, he₂⟩ := eq_edges_of_same_crossing_curves hf hsub hf_cont
        hab₁ hcd₁ hcd₂ hab₂ hne_ℓ₁ h1 h2 hz₁a hz₁c hz₂c hz₂a
      rw [he₁, he₂, Sym2.eq_swap]
  have hC_le : C.ncard ≤ #target := by
    rw [← Set.ncard_coe_finset, ← hmap_inj.ncard_image]
    exact Set.ncard_le_ncard (Set.image_subset_iff.mpr hmap_mem) (finite_toSet target)
  have htarget_card : 2 * #target ≤ #L.offDiag := by
    have hfib : ∑ e ∈ target, #(L.offDiag.filter fun p ↦ s(p.1, p.2) = e) = #L.offDiag :=
      (sum_card_fiberwise_eq_card_filter _ _ _).trans (by
        rw [filter_true_of_mem]; intro p hp; exact mem_image.mpr ⟨p, hp, rfl⟩)
    rw [← hfib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun e he ↦ ?_
    obtain ⟨⟨ℓ₁, ℓ₂⟩, hp, rfl⟩ := mem_image.mp he
    have hne : ℓ₁ ≠ ℓ₂ := (mem_offDiag.mp hp).2.2
    have hsub_pair : ({(ℓ₁, ℓ₂), (ℓ₂, ℓ₁)} : Finset _) ⊆
        L.offDiag.filter fun p ↦ s(p.1, p.2) = s(ℓ₁, ℓ₂) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨hp, rfl⟩
      · exact mem_filter.mpr ⟨mem_offDiag.mpr
          ⟨(mem_offDiag.mp hp).2.1, (mem_offDiag.mp hp).1, hne.symm⟩, Sym2.eq_swap⟩
    have hpair : #({(ℓ₁, ℓ₂), (ℓ₂, ℓ₁)} : Finset _) = 2 :=
      card_pair (fun h ↦ hne (congrArg Prod.fst h))
    calc 2 = #({(ℓ₁, ℓ₂), (ℓ₂, ℓ₁)} : Finset _) := hpair.symm
      _ ≤ #(L.offDiag.filter fun p ↦ s(p.1, p.2) = s(ℓ₁, ℓ₂)) := card_le_card hsub_pair
  have hoff_le : #L.offDiag ≤ #L ^ 2 := by rw [offDiag_card, sq]; exact Nat.sub_le _ _
  change 2 * C.ncard ≤ #L ^ 2; omega

end CurveIncidenceGraph

/-! ### 3. Inductive Step and Iterated Convex Sumset Bounds -/

section IteratedBounds

private lemma strictConvexOn_card_nsmul_step_large {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) {A : Finset ℝ} (hA : (↑A : Set ℝ) ⊆ I)
    (hcard : 9 ≤ #A) (k : ℕ) :
    (1 / 512 : ℝ) * ((#(k • A) : ℝ) * (#(k • A.image f) : ℝ)) * (#A : ℝ) ^ 3 ≤
      ((#((k + 1) • A) : ℝ) * (#((k + 1) • A.image f) : ℝ)) ^ 2 := by
  classical
  have hAne : A.Nonempty := card_pos.mp (by omega)
  set m₀ := A.min' hAne; set M₀ := A.max' hAne
  have hm₀A : m₀ ∈ A := min'_mem A hAne; have hM₀A : M₀ ∈ A := max'_mem A hAne
  have hmM_ne : m₀ ≠ M₀ := by
    intro heq
    have hsub1 : A ⊆ {m₀} := fun x hx ↦ mem_singleton.mpr
      (le_antisymm (heq ▸ le_max' A x hx) (min'_le A x hx))
    have := card_le_card hsub1; simp only [card_singleton] at this; omega
  set A' := (A.erase m₀).erase M₀
  have hM₀_er : M₀ ∈ A.erase m₀ := mem_erase.mpr ⟨hmM_ne.symm, hM₀A⟩
  have hcardA' : #A' = #A - 2 := by
    rw [card_erase_of_mem hM₀_er, card_erase_of_mem hm₀A]; omega
  have hA'ne : A'.Nonempty := card_pos.mp (by omega)
  set a_lo := A'.min' hA'ne; set a_hi := A'.max' hA'ne
  have halo_mem : a_lo ∈ A' := min'_mem A' hA'ne
  have hahi_mem : a_hi ∈ A' := max'_mem A' hA'ne
  have halo_gt : m₀ < a_lo := by
    have h1 : a_lo ≠ m₀ := (mem_erase.mp (mem_of_mem_erase halo_mem)).1
    exact lt_of_le_of_ne (min'_le A a_lo (mem_of_mem_erase (mem_of_mem_erase halo_mem))) h1.symm
  have hahi_lt : a_hi < M₀ := by
    have h1 : a_hi ≠ M₀ := (mem_erase.mp hahi_mem).1
    exact lt_of_le_of_ne (le_max' A a_hi (mem_of_mem_erase (mem_of_mem_erase hahi_mem))) h1
  have hIoo_sub : Set.Ioo m₀ M₀ ⊆ interior I :=
    interior_maximal (fun x hx ↦ hf.1.ordConnected.out (hA hm₀A) (hA hM₀A) ⟨hx.1.le, hx.2.le⟩)
      isOpen_Ioo
  have hIcc_int : Set.Icc a_lo a_hi ⊆ interior I :=
    fun x hx ↦ hIoo_sub ⟨lt_of_lt_of_le halo_gt hx.1, lt_of_le_of_lt hx.2 hahi_lt⟩
  have hIcc_sub : Set.Icc a_lo a_hi ⊆ I := hIcc_int.trans interior_subset
  have hf_cont : ContinuousOn f (Set.Icc a_lo a_hi) :=
    hf.convexOn.continuousOn_interior.mono hIcc_int
  set P : Finset (ℝ × ℝ) := ((k + 1) • A) ×ˢ ((k + 1) • A.image f)
  set L : Finset (ℝ × ℝ) := (k • A) ×ˢ (k • A.image f)
  set G := curveIncidenceGraph P L f a_lo a_hi
  have hP_card : #P = #((k + 1) • A) * #((k + 1) • A.image f) := card_product _ _
  have hL_card : #L = #(k • A) * #(k • A.image f) := card_product _ _
  have hdeg_curve : ∀ ℓ ∈ L, #A' ≤ #(P.filter fun p ↦ onCurve f a_lo a_hi ℓ p) := by
    rintro ⟨u, v⟩ hℓ
    obtain ⟨hu, hv⟩ := mem_product.mp hℓ
    let emb : ℝ → ℝ × ℝ := fun a ↦ (u + a, v + f a)
    have hinj : Set.InjOn emb (A' : Set ℝ) := fun a₁ _ a₂ _ h ↦
      add_left_cancel (congrArg Prod.fst h)
    have hmaps : A'.image emb ⊆ P.filter fun p ↦ onCurve f a_lo a_hi (u, v) p := by
      intro p hp
      obtain ⟨a, ha', rfl⟩ := mem_image.mp hp
      have haA : a ∈ A := mem_of_mem_erase (mem_of_mem_erase ha')
      have hua : u + a ∈ (k + 1) • A := by
        rw [succ_nsmul]; exact mem_add.mpr ⟨u, hu, a, haA, rfl⟩
      have hvf : v + f a ∈ (k + 1) • A.image f := by
        rw [succ_nsmul]; exact mem_add.mpr ⟨v, hv, f a, mem_image_of_mem f haA, rfl⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hua, hvf⟩, ?_, ?_⟩
      · dsimp only [emb]; rw [add_sub_cancel_left]
        exact ⟨min'_le A' a ha', le_max' A' a ha'⟩
      · dsimp only [emb]; rw [add_sub_cancel_left, add_comm]
    calc #A' = #(A'.image emb) := (card_image_of_injOn hinj).symm
      _ ≤ #(P.filter fun p ↦ onCurve f a_lo a_hi (u, v) p) := card_le_card hmaps
  have hE_ge : #L * #A ≤ 2 * G.edgeSet.ncard := by
    have hsum := curveIncidenceGraph_edgeSet_ncard hf hIcc_sub P L
    have hterm : ∑ _ℓ ∈ L, (#A' - 1) ≤ ∑ ℓ ∈ L, (consecCurveEdges P f a_lo a_hi ℓ).ncard := by
      refine sum_le_sum fun ℓ hℓ ↦ ?_
      rw [ncard_consecCurveEdges]; have := hdeg_curve ℓ hℓ; omega
    rw [sum_const, smul_eq_mul, ← hsum] at hterm
    have hA_le : #A ≤ 2 * (#A' - 1) := by omega
    calc #L * #A ≤ #L * (2 * (#A' - 1)) := Nat.mul_le_mul_left #L hA_le
      _ = 2 * (#L * (#A' - 1)) := by ring
      _ ≤ 2 * G.edgeSet.ncard := Nat.mul_le_mul_left 2 hterm
  have hP_real : (#P : ℝ) = (#((k + 1) • A) : ℝ) * (#((k + 1) • A.image f) : ℝ) := by
    exact_mod_cast hP_card
  have hL_real : (#L : ℝ) = (#(k • A) : ℝ) * (#(k • A.image f) : ℝ) := by
    exact_mod_cast hL_card
  by_cases hsparse : G.edgeSet.ncard < 4 * #P
  · have hLA_le : #L * #A ≤ 8 * #P := by omega
    have hA_le_P1 : #A ≤ #((k + 1) • A) := card_le_card_nsmul (Nat.succ_ne_zero k)
    have hfA_le_P2 : #(A.image f) ≤ #((k + 1) • A.image f) :=
      card_le_card_nsmul (Nat.succ_ne_zero k)
    have hfib := card_le_two_mul_card_image_of_strictConvexOn hf hA
    have hAsq_le : #A ^ 2 ≤ 2 * #P := by
      calc #A ^ 2 = #A * #A := sq #A
        _ ≤ #((k + 1) • A) * (2 * #(A.image f)) := Nat.mul_le_mul hA_le_P1 hfib
        _ = 2 * (#((k + 1) • A) * #(A.image f)) := by ring
        _ ≤ 2 * (#((k + 1) • A) * #((k + 1) • A.image f)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hfA_le_P2)
        _ = 2 * #P := by rw [hP_card]
    have hLA_real : (#L : ℝ) * (#A : ℝ) ≤ 8 * (#P : ℝ) := by exact_mod_cast hLA_le
    have hAsq_real : (#A : ℝ) ^ 2 ≤ 2 * (#P : ℝ) := by exact_mod_cast hAsq_le
    have hprod : ((#L : ℝ) * (#A : ℝ)) * (#A : ℝ) ^ 2 ≤ (8 * (#P : ℝ)) * (2 * (#P : ℝ)) :=
      mul_le_mul hLA_real hAsq_real (by positivity) (by positivity)
    rw [← hL_real, ← hP_real]; nlinarith [sq_nonneg (#P : ℝ)]
  · push Not at hsparse
    have hV : Nat.card {p : ℝ × ℝ // p ∈ P} = #P := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have hcross : G.edgeSet.ncard ^ 3 ≤ 64 * G.pairCrossingNumber * #P ^ 2 := by
      rw [← hV]
      exact SimpleGraph.ncard_edgeSet_pow_three_le_pairCrossingNumber G (hV.symm ▸ hsparse)
    have hcr_le : 2 * G.pairCrossingNumber ≤ #L ^ 2 :=
      (Nat.mul_le_mul_left 2
        (isGoodDrawing_curveIncidenceGraph hf hIcc_sub hf_cont P L).pairCrossingNumber_le).trans
        (pairCrossingCount_curveIncidenceGraph_le hf hIcc_sub hf_cont P L)
    have hcube : G.edgeSet.ncard ^ 3 ≤ 32 * #L ^ 2 * #P ^ 2 := by
      have h2 : 2 * G.edgeSet.ncard ^ 3 ≤ 2 * (32 * #L ^ 2 * #P ^ 2) := by
        calc 2 * G.edgeSet.ncard ^ 3
            ≤ 2 * (64 * G.pairCrossingNumber * #P ^ 2) := Nat.mul_le_mul_left 2 hcross
          _ = 64 * (2 * G.pairCrossingNumber) * #P ^ 2 := by ring
          _ ≤ 64 * #L ^ 2 * #P ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hcr_le)
          _ = 2 * (32 * #L ^ 2 * #P ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by decide)
    have hL_pos : 0 < #L := by
      rw [hL_card]
      exact Nat.mul_pos ((hAne.nsmul).card_pos) (((hAne.image f).nsmul).card_pos)
    have hLA_cube : #L ^ 3 * #A ^ 3 ≤ 256 * #L ^ 2 * #P ^ 2 := by
      calc #L ^ 3 * #A ^ 3 = (#L * #A) ^ 3 := by ring
        _ ≤ (2 * G.edgeSet.ncard) ^ 3 := Nat.pow_le_pow_left hE_ge 3
        _ = 8 * G.edgeSet.ncard ^ 3 := by ring
        _ ≤ 8 * (32 * #L ^ 2 * #P ^ 2) := Nat.mul_le_mul_left 8 hcube
        _ = 256 * #L ^ 2 * #P ^ 2 := by ring
    have hcancel : #L * #A ^ 3 ≤ 256 * #P ^ 2 := by
      have hmul : #L ^ 2 * (#L * #A ^ 3) ≤ #L ^ 2 * (256 * #P ^ 2) := by
        calc #L ^ 2 * (#L * #A ^ 3) = #L ^ 3 * #A ^ 3 := by ring
          _ ≤ 256 * #L ^ 2 * #P ^ 2 := hLA_cube
          _ = #L ^ 2 * (256 * #P ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hL_pos)
    have hreal : (#L : ℝ) * (#A : ℝ) ^ 3 ≤ 256 * (#P : ℝ) ^ 2 := by exact_mod_cast hcancel
    rw [← hL_real, ← hP_real]; nlinarith [sq_nonneg (#P : ℝ)]

private lemma strictConvexOn_card_nsmul_step {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) {A : Finset ℝ} (hA : (↑A : Set ℝ) ⊆ I) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 512 : ℝ) * ((#(k • A) : ℝ) * (#(k • A.image f) : ℝ)) * (#A : ℝ) ^ 3 ≤
      ((#((k + 1) • A) : ℝ) * (#((k + 1) • A.image f) : ℝ)) ^ 2 := by
  rcases eq_or_ne #A 0 with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    positivity
  · by_cases hsmall : #A ≤ 8
    · have hAne : A.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hpos)
      have hk1 : 1 ≤ #(k • A) := hAne.nsmul.card_pos
      have hk2 : 1 ≤ #(k • A.image f) := (hAne.image f).nsmul.card_pos
      have hm1 : #(k • A) ≤ #((k + 1) • A) :=
        card_nsmul_mono (Nat.one_le_iff_ne_zero.mp hk) (Nat.le_succ k)
      have hm2 : #(k • A.image f) ≤ #((k + 1) • A.image f) :=
        card_nsmul_mono (Nat.one_le_iff_ne_zero.mp hk) (Nat.le_succ k)
      set X : ℝ := (#(k • A) : ℝ) * (#(k • A.image f) : ℝ)
      set Y : ℝ := (#((k + 1) • A) : ℝ) * (#((k + 1) • A.image f) : ℝ)
      have hX1 : 1 ≤ X := by
        have h1 : (1 : ℝ) ≤ (#(k • A) : ℝ) := by exact_mod_cast hk1
        have h2 : (1 : ℝ) ≤ (#(k • A.image f) : ℝ) := by exact_mod_cast hk2
        nlinarith
      have hXY : X ≤ Y := mul_le_mul (Nat.cast_le.mpr hm1) (Nat.cast_le.mpr hm2)
        (by positivity) (by positivity)
      have hAcube : (#A : ℝ) ^ 3 ≤ 512 := by
        have hA8 : (#A : ℝ) ≤ 8 := by exact_mod_cast hsmall
        calc (#A : ℝ) ^ 3 ≤ 8 ^ 3 := pow_le_pow_left₀ (by positivity) hA8 3
          _ = 512 := by norm_num
      calc (1 / 512 : ℝ) * X * (#A : ℝ) ^ 3
          ≤ (1 / 512 : ℝ) * X * 512 := mul_le_mul_of_nonneg_left hAcube (by positivity)
        _ = X := by ring
        _ ≤ X ^ 2 := by nlinarith
        _ ≤ Y ^ 2 := pow_le_pow_left₀ (by linarith) hXY 2
    · exact strictConvexOn_card_nsmul_step_large hf hA (by omega) k

/-- **Elekes–Nathanson–Ruzsa inductive step**: there exists an absolute constant `c₀ > 0`
(concretely `c₀ = 1 / 512`) such that for every real subset `I ⊆ ℝ`, every `f : ℝ → ℝ` strictly
convex or strictly concave on `I`, every finite subset `A ⊆ I`, and every `k ≥ 1`,
$$c_0 \bigl(|k A| \cdot |k f(A)|\bigr) |A|^3 \le \bigl(|(k + 1) A| \cdot |(k + 1) f(A)|\bigr)^2.$$
-/
theorem exists_const_card_nsmul_mul_card_nsmul_image_step :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {I : Set ℝ} {f : ℝ → ℝ},
      (StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) →
      ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ I → ∀ {k : ℕ}, 1 ≤ k →
        c₀ * ((#(k • A) : ℝ) * (#(k • A.image f) : ℝ)) * (#A : ℝ) ^ 3 ≤
          ((#((k + 1) • A) : ℝ) * (#((k + 1) • A.image f) : ℝ)) ^ 2 := by
  refine ⟨1 / 512, by norm_num, fun {I f} hf {A} hA {k} hk ↦ ?_⟩
  rcases hf with hconv | hconc
  · exact strictConvexOn_card_nsmul_step hconv hA hk
  · have hstep := strictConvexOn_card_nsmul_step hconc.neg hA hk
    rw [card_nsmul_image_neg_fun A f k, card_nsmul_image_neg_fun A f (k + 1)] at hstep
    exact hstep

/-- **Elekes–Nathanson–Ruzsa iterated convex sumset theorem (product form)**: for every `k ≥ 1`,
there exists a constant `c > 0` such that for every `I ⊆ ℝ`, every `f : ℝ → ℝ` strictly convex or
strictly concave on `I`, and every finite `A ⊆ I`,
$$c \, |A|^{3 - 2^{-(k - 1)}} \le |k A| \cdot |k f(A)|.$$ -/
theorem exists_const_card_nsmul_mul_card_nsmul_image_ge (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : Set ℝ} {f : ℝ → ℝ},
      (StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) →
      ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ I →
        c * (#A : ℝ) ^ ((3 : ℝ) - (2 : ℝ) ^ (-((k - 1 : ℕ) : ℝ))) ≤
          (#(k • A) : ℝ) * (#(k • A.image f) : ℝ) := by
  obtain ⟨c₀, hc₀, hstep⟩ := exists_const_card_nsmul_mul_card_nsmul_image_step
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨1 / 2, by norm_num, fun {I f} hf {A} hA ↦ ?_⟩
    have hexp : (3 : ℝ) - (2 : ℝ) ^ (-((1 - 1 : ℕ) : ℝ)) = 2 := by norm_num
    rw [hexp, Real.rpow_ofNat, one_nsmul, one_nsmul]
    have hfib := card_le_two_mul_card_image_of_strictConvexOn_or_strictConcaveOn hf hA
    have hmul : #A ^ 2 ≤ 2 * (#A * #(A.image f)) := by
      calc #A ^ 2 = #A * #A := sq #A
        _ ≤ #A * (2 * #(A.image f)) := Nat.mul_le_mul_left #A hfib
        _ = 2 * (#A * #(A.image f)) := by ring
    have hreal : (#A : ℝ) ^ 2 ≤ 2 * ((#A : ℝ) * (#(A.image f) : ℝ)) := by exact_mod_cast hmul
    linarith
  | succ m hm ih =>
    obtain ⟨c_m, hc_m, hbound_m⟩ := ih
    refine ⟨Real.sqrt (c₀ * c_m), Real.sqrt_pos.mpr (mul_pos hc₀ hc_m), fun {I f} hf {A} hA ↦ ?_⟩
    set p_next : ℝ := (3 : ℝ) - (2 : ℝ) ^ (-(((m + 1) - 1 : ℕ) : ℝ))
    rcases eq_or_ne #A 0 with h0 | hpos
    · have hp_pos : 0 < p_next := by
        have hle1 : (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg m))
        rw [Real.rpow_zero] at hle1; dsimp [p_next]; linarith
      rw [h0, Nat.cast_zero, Real.zero_rpow hp_pos.ne', mul_zero]; positivity
    · have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos)
      set p_curr : ℝ := (3 : ℝ) - (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ))
      have hexp_rel : p_next * 2 = p_curr + 3 := by
        have hm1_eq : -((m - 1 : ℕ) : ℝ) = -(m : ℝ) + 1 := by
          have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
          linarith
        have hpow2 : (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ)) = 2 * (2 : ℝ) ^ (-(m : ℝ)) := by
          rw [hm1_eq, Real.rpow_add_one (by norm_num)]; ring
        dsimp [p_next, p_curr]; rw [hpow2]; ring
      have hsq_lhs : (Real.sqrt (c₀ * c_m) * (#A : ℝ) ^ p_next) ^ 2 =
          c₀ * (c_m * (#A : ℝ) ^ p_curr) * (#A : ℝ) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((#A : ℝ) ^ p_next) 2,
          ← Real.rpow_mul hA_pos.le, Nat.cast_ofNat, hexp_rel,
          Real.rpow_add hA_pos, Real.rpow_ofNat]
        ring
      have hsq_le : (Real.sqrt (c₀ * c_m) * (#A : ℝ) ^ p_next) ^ 2 ≤
          ((#((m + 1) • A) : ℝ) * (#((m + 1) • A.image f) : ℝ)) ^ 2 := by
        rw [hsq_lhs]
        calc c₀ * (c_m * (#A : ℝ) ^ p_curr) * (#A : ℝ) ^ 3
            ≤ c₀ * ((#(m • A) : ℝ) * (#(m • A.image f) : ℝ)) * (#A : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hbound_m hf hA) hc₀.le) (by positivity)
          _ ≤ ((#((m + 1) • A) : ℝ) * (#((m + 1) • A.image f) : ℝ)) ^ 2 := hstep hf hA hm
      exact le_of_sq_le_sq hsq_le (by positivity)

/-- **Elekes–Nathanson–Ruzsa iterated convex sumset theorem (maximum form)**: for every `k ≥ 1`,
there exists a constant `c > 0` such that for every `I ⊆ ℝ`, every `f : ℝ → ℝ` strictly convex or
strictly concave on `I`, and every finite `A ⊆ I`,
$$c \, |A|^{3 / 2 - 2^{-k}} \le \max\bigl(|k A|, \, |k f(A)|\bigr).$$ -/
theorem exists_const_max_card_nsmul_card_nsmul_image_ge (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : Set ℝ} {f : ℝ → ℝ},
      (StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) →
      ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ I →
        c * (#A : ℝ) ^ ((3 : ℝ) / 2 - (2 : ℝ) ^ (-(k : ℝ))) ≤
          max (#(k • A) : ℝ) (#(k • A.image f) : ℝ) := by
  obtain ⟨c₁, hc₁, hprod⟩ := exists_const_card_nsmul_mul_card_nsmul_image_ge k hk
  refine ⟨Real.sqrt c₁, Real.sqrt_pos.mpr hc₁, fun {I f} hf {A} hA ↦ ?_⟩
  set q : ℝ := (3 : ℝ) / 2 - (2 : ℝ) ^ (-(k : ℝ))
  rcases eq_or_ne #A 0 with h0 | hpos
  · have hq_pos : 0 < q := by
      have hk_le : -(k : ℝ) ≤ -1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hpow_le : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
      have hhalf : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
      rw [hhalf] at hpow_le; dsimp [q]; linarith
    rw [h0, Nat.cast_zero, Real.zero_rpow hq_pos.ne', mul_zero]
    exact le_max_of_le_left (Nat.cast_nonneg _)
  · have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos)
    have hq2 : q * 2 = (3 : ℝ) - (2 : ℝ) ^ (-((k - 1 : ℕ) : ℝ)) := by
      have hk1 : -((k - 1 : ℕ) : ℝ) = -(k : ℝ) + 1 := by
        have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
        linarith
      have hpow : (2 : ℝ) ^ (-((k - 1 : ℕ) : ℝ)) = 2 * (2 : ℝ) ^ (-(k : ℝ)) := by
        rw [hk1, Real.rpow_add_one (by norm_num)]; ring
      dsimp [q]; rw [hpow]; ring
    have hsq : (Real.sqrt c₁ * (#A : ℝ) ^ q) ^ 2 ≤
        (max (#(k • A) : ℝ) (#(k • A.image f) : ℝ)) ^ 2 := by
      calc (Real.sqrt c₁ * (#A : ℝ) ^ q) ^ 2
          = c₁ * (#A : ℝ) ^ (q * 2) := by
            rw [mul_pow, Real.sq_sqrt hc₁.le, ← Real.rpow_natCast ((#A : ℝ) ^ q) 2,
              ← Real.rpow_mul hA_pos.le, Nat.cast_ofNat]
        _ = c₁ * (#A : ℝ) ^ ((3 : ℝ) - (2 : ℝ) ^ (-((k - 1 : ℕ) : ℝ))) := by rw [hq2]
        _ ≤ (#(k • A) : ℝ) * (#(k • A.image f) : ℝ) := hprod hf hA
        _ ≤ (max (#(k • A) : ℝ) (#(k • A.image f) : ℝ)) ^ 2 := by
            rw [sq]
            exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (by positivity)
              (le_max_of_le_left (Nat.cast_nonneg _))
    exact le_of_sq_le_sq hsq (le_max_of_le_left (Nat.cast_nonneg _))

/-- **Elekes–Nathanson–Ruzsa two-fold convex sumset bound (`k = 2`)**: there exists an absolute
constant `c > 0` such that for every `I ⊆ ℝ`, every `f : ℝ → ℝ` strictly convex or strictly
concave on `I`, and every finite `A ⊆ I`,
$$c \, |A|^5 \le |A + A|^2 \, |f(A) + f(A)|^2.$$ -/
theorem exists_const_card_add_sq_mul_card_image_add_sq_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : Set ℝ} {f : ℝ → ℝ},
      (StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) →
      ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ I →
        c * (#A : ℝ) ^ 5 ≤ (#(A + A) : ℝ) ^ 2 * (#(A.image f + A.image f) : ℝ) ^ 2 := by
  obtain ⟨c₀, hc₀, hstep⟩ := exists_const_card_nsmul_mul_card_nsmul_image_step
  refine ⟨c₀ / 2, half_pos hc₀, fun {I f} hf {A} hA ↦ ?_⟩
  have h1 := hstep hf hA (le_refl 1)
  rw [one_nsmul, one_nsmul, two_nsmul, two_nsmul, mul_pow] at h1
  have hfib := card_le_two_mul_card_image_of_strictConvexOn_or_strictConcaveOn hf hA
  have hAsq : (#A : ℝ) ^ 2 ≤ 2 * ((#A : ℝ) * (#(A.image f) : ℝ)) := by
    have hnat : #A ^ 2 ≤ 2 * (#A * #(A.image f)) := by
      calc #A ^ 2 = #A * #A := sq #A
        _ ≤ #A * (2 * #(A.image f)) := Nat.mul_le_mul_left #A hfib
        _ = 2 * (#A * #(A.image f)) := by ring
    exact_mod_cast hnat
  calc (c₀ / 2) * (#A : ℝ) ^ 5
      = (c₀ / 2) * (#A : ℝ) ^ 2 * (#A : ℝ) ^ 3 := by ring
    _ ≤ (c₀ / 2) * (2 * ((#A : ℝ) * (#(A.image f) : ℝ))) * (#A : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAsq (by positivity)) (by positivity)
    _ = c₀ * ((#A : ℝ) * (#(A.image f) : ℝ)) * (#A : ℝ) ^ 3 := by ring
    _ ≤ (#(A + A) : ℝ) ^ 2 * (#(A.image f + A.image f) : ℝ) ^ 2 := h1

/-- **Elekes–Nathanson–Ruzsa eight-fold convex sumset bound (`k = 8`)**: there exists an absolute
constant `c > 0` such that for every `I ⊆ ℝ`, every `f : ℝ → ℝ` strictly convex or strictly
concave on `I`, and every finite `A ⊆ I`,
$$c \, |A|^{383 / 128} \le |8 A| \cdot |8 f(A)|.$$ -/
theorem exists_const_card_eight_nsmul_mul_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : Set ℝ} {f : ℝ → ℝ},
      (StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) →
      ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ I →
        c * (#A : ℝ) ^ ((383 : ℝ) / 128) ≤
          (#((8 : ℕ) • A) : ℝ) * (#((8 : ℕ) • A.image f) : ℝ) := by
  obtain ⟨c, hc, h8⟩ := exists_const_card_nsmul_mul_card_nsmul_image_ge 8 (by decide)
  have hexp : (3 : ℝ) - (2 : ℝ) ^ (-((8 - 1 : ℕ) : ℝ)) = (383 : ℝ) / 128 := by norm_num
  refine ⟨c, hc, fun {I f} hf {A} hA ↦ ?_⟩
  simpa only [hexp] using h8 hf hA

end IteratedBounds

/-! ### 4. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma strictConvexOn_sq_univ : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = a * (a + b) * x ^ 2 + b * (a + b) * y ^ 2 - (a * x + b * y) ^ 2 := by
          rw [hab, mul_one, mul_one]
      _ = a * b * (x - y) ^ 2 := by ring
  linarith

/-- **Non-vacuity witness on `f(x) = x ^ 2`**: `x ↦ x ^ 2` is strictly convex on `Set.univ`, and
on `A = {0, 1, 2} ⊆ ℝ` (`#A = 3`) the two-fold sumsets satisfy `#(A + A) = 5` and
`#(A.image (· ^ 2) + A.image (· ^ 2)) = 6`. -/
theorem exists_strictConvexOn_sq_sumset_witness :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) ∧
      ∃ A : Finset ℝ, #A = 3 ∧ (↑A : Set ℝ) ⊆ Set.univ ∧
        #(A + A) = 5 ∧ #(A.image (fun x : ℝ ↦ x ^ 2) + A.image (fun x : ℝ ↦ x ^ 2)) = 6 := by
  refine ⟨strictConvexOn_sq_univ, ?_⟩
  let A_nat : Finset ℕ := {0, 1, 2}
  let emb : ℕ ↪ ℝ := ⟨Nat.cast, Nat.cast_injective⟩
  have hmap_add : ∀ S T : Finset ℕ, S.map emb + T.map emb = (S + T).map emb := by
    intro S T; ext x; simp only [mem_add, mem_map, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, Nat.cast_add a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, (Nat.cast_add a b).symm⟩
  have himg_sq : (A_nat.map emb).image (fun x : ℝ ↦ x ^ 2) = (A_nat.image (· ^ 2)).map emb := by
    ext y; simp only [mem_image, mem_map, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a ^ 2, ⟨a, ha, rfl⟩, by push_cast; rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ⟨a, ha, rfl⟩, by push_cast; rfl⟩
  refine ⟨A_nat.map emb, ?_, Set.subset_univ _, ?_, ?_⟩
  · rw [card_map]; decide
  · rw [hmap_add, card_map]; decide
  · rw [himg_sq, hmap_add, card_map]; decide

/-- **Arithmetic-progression upper bound on `f = id`**: for every `N : ℕ`, the progression
`A = (Finset.range N).image (Nat.cast : ℕ → ℝ)` has `#A = N` and satisfies
`|2 A|^2 * |2 (A.image id)|^2 ≤ 16 N^4`. -/
theorem card_two_nsmul_image_cast_range_id_le (N : ℕ) :
    #((Finset.range N).image (Nat.cast : ℕ → ℝ)) = N ∧
      (#((2 : ℕ) • ((Finset.range N).image (Nat.cast : ℕ → ℝ))) : ℝ) ^ 2 *
        (#((2 : ℕ) • (((Finset.range N).image (Nat.cast : ℕ → ℝ)).image id)) : ℝ) ^ 2 ≤
          16 * (N : ℝ) ^ 4 := by
  set A : Finset ℝ := (Finset.range N).image (Nat.cast : ℕ → ℝ)
  have hcardA : #A = N := by rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have hid : A.image id = A := image_id
  have hcard2A : #((2 : ℕ) • A) ≤ 2 * N := by
    rw [two_nsmul]
    have hsub : A + A ⊆ (Finset.range (2 * N)).image (Nat.cast : ℕ → ℝ) := by
      intro x hx
      obtain ⟨_, ha, _, hb, rfl⟩ := mem_add.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      rw [mem_range] at hi hj
      exact mem_image.mpr ⟨i + j, mem_range.mpr (by omega), Nat.cast_add i j⟩
    calc #(A + A) ≤ #((Finset.range (2 * N)).image (Nat.cast : ℕ → ℝ)) := card_le_card hsub
      _ = 2 * N := by rw [card_image_of_injective _ Nat.cast_injective, card_range]
  refine ⟨hcardA, ?_⟩
  rw [hid]
  have hreal : (#((2 : ℕ) • A) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hcard2A
  calc (#((2 : ℕ) • A) : ℝ) ^ 2 * (#((2 : ℕ) • A) : ℝ) ^ 2
      = (#((2 : ℕ) • A) : ℝ) ^ 4 := by ring
    _ ≤ (2 * (N : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hreal 4
    _ = 16 * (N : ℝ) ^ 4 := by ring

/-- **Sharpness of strict convexity / concavity**: when `f = id`, there is no positive constant
`c > 0` satisfying `c * |A|^5 ≤ |A + A|^2 * |f(A) + f(A)|^2` for all finite `A ⊆ ℝ`, showing that
`StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f` cannot be omitted from
`Finset.exists_const_card_add_sq_mul_card_image_add_sq_ge`. -/
theorem not_exists_const_card_add_sq_mul_card_image_id_add_sq_ge :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      c * (#A : ℝ) ^ 5 ≤ (#(A + A) : ℝ) ^ 2 * (#(A.image id + A.image id) : ℝ) ^ 2 := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (16 / c)
  set N : ℕ := M + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcN : 16 < c * (N : ℝ) := by
    have hMN : (M : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self M
    have hdiv : 16 / c < (N : ℝ) := lt_trans hM hMN
    rw [div_lt_iff₀ hc] at hdiv; linarith
  obtain ⟨hcard, hupper⟩ := card_two_nsmul_image_cast_range_id_le N
  set A : Finset ℝ := (Finset.range N).image (Nat.cast : ℕ → ℝ)
  have hlower := hbound A
  rw [hcard, ← two_nsmul, ← two_nsmul] at hlower
  have h54 : c * (N : ℝ) ^ 5 ≤ 16 * (N : ℝ) ^ 4 := hlower.trans hupper
  have hN4 : (0 : ℝ) < (N : ℝ) ^ 4 := pow_pos hN_pos 4
  have hrew : (N : ℝ) ^ 4 * (c * (N : ℝ)) ≤ (N : ℝ) ^ 4 * 16 := by linarith
  have hcN_le : c * (N : ℝ) ≤ 16 := le_of_mul_le_mul_left hrew hN4
  linarith

end Witnesses

end Finset
