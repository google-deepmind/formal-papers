module

public import PaperLib.Analysis.FiniteFieldRestriction.VarietyDuality

import PaperLib.Analysis.FiniteFieldRestriction.VarietyRestriction
import Mathlib.Algebra.Field.ULift
import Mathlib.Tactic.Positivity

/-!
# Finite-Field Flat-Disk Restriction Conjecture, Geometry, and Endpoint Interpolation

Formalization of the $2d$-dimensional finite-field flat disk
$V_d = \{(u, u \cdot u, v, u \cdot v) : u, v \in F^{d - 1}\} \subseteq F^{2d}$ ($d \ge 1$, with
$V_0 = \{0\}$), the open finite-field flat-disk restriction conjecture, its equivalence with the
convex-hull formulation over the Mockenhaupt--Tao volume and $(d - 1)$-plane necessary conditions,
a proof that the conjectured endpoint $L^{2d / (d - 1)} \to L^{2d / (d - 1)}$ implies the full
range via Riesz--Thorin interpolation and monotonicity under standard Lean axioms, and concrete
$\mathbb{F}_3$ witnesses on $V_2 \subseteq \mathbb{F}_3^4$.

## Main declarations

* `FiniteFieldRestriction.flatDiskLift`, `FiniteFieldRestriction.flatDiskFinset`,
  `FiniteFieldRestriction.mem_flatDiskFinset_zero_iff`,
  `FiniteFieldRestriction.mem_flatDiskFinset_succ_iff`,
  `FiniteFieldRestriction.mem_flatDiskFinset_iff`,
  `FiniteFieldRestriction.card_flatDiskFinset_succ`,
  `FiniteFieldRestriction.card_flatDiskFinset`,
  `FiniteFieldRestriction.flatDiskFinset_nonempty`: the flat disk $V_d \subseteq F^{2d}$ and its
  defining quadratic equations and cardinality $|F|^{2d - 2}$ ($d \ge 1$).
* `FiniteFieldRestriction.FlatDiskRestrictionConjecture`,
  `FiniteFieldRestriction.FlatDiskRestrictionConjecture_def`,
  `FiniteFieldRestriction.flatDiskRestrictionConjecture_iff_necessary_conds`,
  `FiniteFieldRestriction.necessary_conds_of_uniform_flatDisk_extensionBestConst`: the canonical
  open conjecture as a `Prop`, equivalence with the four-vertex convex-hull region, and derivation
  of the volume and $(d - 1)$-plane necessary exponents from uniform extension bounds.
* `FiniteFieldRestriction.flatDiskRestrictionConjecture_of_endpoint`: Riesz--Thorin interpolation
  and exponent-monotonicity reduction from the diagonal endpoint $(2d/(d-1), 2d/(d-1))$ under
  standard Lean axioms.
* `FiniteFieldRestriction.card_flatDiskFinset_zmod3`,
  `FiniteFieldRestriction.extensionBestConst_flatDiskFinset_zmod3`: concrete non-degeneracy
  witnesses on $V_2 \subseteq \mathbb{F}_3^4$ under standard Lean axioms.

## References

* Doowon Koh, *Restriction estimates for the flat disks over finite fields*, arXiv:2208.07784
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal NNReal

namespace FiniteFieldRestriction

/-! ### 1. The Finite-Field Flat Disk `V_d ⊆ F^{2d}` -/

section FlatDiskDef

/-- Lifting map $(u, v) \in F^m \times F^m \mapsto (u, u \cdot u, v, u \cdot v) \in F^{2(m + 1)}$
parameterizing the flat disk of dimension $d = m + 1$ inside $F^{2d}$. -/
@[expose] def flatDiskLift {F : Type*} [CommSemiring F] {m : ℕ} (u v : Fin m → F) :
    Fin (2 * (m + 1)) → F :=
  (Fin.append (Fin.snoc u (dotProd u u)) (Fin.snoc v (dotProd u v))) ∘ Fin.cast (by omega)

theorem flatDiskLift_def {F : Type*} [CommSemiring F] {m : ℕ} (u v : Fin m → F) :
    flatDiskLift u v =
      (Fin.append (Fin.snoc u (dotProd u u)) (Fin.snoc v (dotProd u v))) ∘
        Fin.cast (by omega) := rfl

private lemma flatDiskLift_cast_first {F : Type*} [CommSemiring F] {m : ℕ}
    (u v : Fin m → F) (i : Fin m) :
    flatDiskLift u v ⟨i.val, by omega⟩ = u i := by
  rw [flatDiskLift_def]
  dsimp only [Function.comp_apply]
  have hcast : Fin.cast (by omega : 2 * (m + 1) = (m + 1) + (m + 1)) ⟨i.val, by omega⟩ =
      Fin.castAdd (m + 1) (Fin.castSucc i) := by ext; rfl
  rw [hcast, Fin.append_left, Fin.snoc_castSucc]

private lemma flatDiskLift_cast_mid {F : Type*} [CommSemiring F] {m : ℕ}
    (u v : Fin m → F) :
    flatDiskLift u v ⟨m, by omega⟩ = dotProd u u := by
  rw [flatDiskLift_def]
  dsimp only [Function.comp_apply]
  have hcast : Fin.cast (by omega : 2 * (m + 1) = (m + 1) + (m + 1)) ⟨m, by omega⟩ =
      Fin.castAdd (m + 1) (Fin.last m) := by ext; rfl
  rw [hcast, Fin.append_left, Fin.snoc_last]

private lemma flatDiskLift_cast_second {F : Type*} [CommSemiring F] {m : ℕ}
    (u v : Fin m → F) (i : Fin m) :
    flatDiskLift u v ⟨(m + 1) + i.val, by omega⟩ = v i := by
  rw [flatDiskLift_def]
  dsimp only [Function.comp_apply]
  have hcast :
      Fin.cast (by omega : 2 * (m + 1) = (m + 1) + (m + 1)) ⟨(m + 1) + i.val, by omega⟩ =
        Fin.natAdd (m + 1) (Fin.castSucc i) := by ext; rfl
  rw [hcast, Fin.append_right, Fin.snoc_castSucc]

private lemma flatDiskLift_cast_last {F : Type*} [CommSemiring F] {m : ℕ}
    (u v : Fin m → F) :
    flatDiskLift u v ⟨2 * m + 1, by omega⟩ = dotProd u v := by
  rw [flatDiskLift_def]
  dsimp only [Function.comp_apply]
  have hcast :
      Fin.cast (by omega : 2 * (m + 1) = (m + 1) + (m + 1)) ⟨2 * m + 1, by omega⟩ =
        Fin.natAdd (m + 1) (Fin.last m) := by ext; simp [Fin.natAdd]; omega
  rw [hcast, Fin.append_right, Fin.snoc_last]

private lemma flatDiskLift_injective {F : Type*} [CommSemiring F] {m : ℕ} :
    Function.Injective (fun p : (Fin m → F) × (Fin m → F) ↦ flatDiskLift p.1 p.2) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  have hu : u₁ = u₂ := funext fun i ↦ by
    have hi := congrFun h ⟨i.val, by omega⟩
    simpa [flatDiskLift_cast_first] using hi
  have hv : v₁ = v₂ := funext fun i ↦ by
    have hi := congrFun h ⟨(m + 1) + i.val, by omega⟩
    simpa [flatDiskLift_cast_second] using hi
  exact Prod.ext hu hv

/-- The $2d$-dimensional finite-field flat disk $V_d \subseteq F^{2d}$, equal to $\{0\}$ for
$d = 0$ and $\{(u, u \cdot u, v, u \cdot v) : u, v \in F^{d - 1}\}$ for $d \ge 1$. -/
def flatDiskFinset (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] :
    (d : ℕ) → Finset (Fin (2 * d) → F)
  | 0 => {0}
  | m + 1 =>
    (Finset.univ ×ˢ Finset.univ).image fun p : (Fin m → F) × (Fin m → F) ↦
      flatDiskLift p.1 p.2

@[simp] theorem mem_flatDiskFinset_zero_iff {F : Type*} [CommSemiring F] [Fintype F]
    [DecidableEq F] (x : Fin (2 * 0) → F) :
    x ∈ flatDiskFinset F 0 ↔ x = 0 := by
  simp [flatDiskFinset]

@[simp] theorem mem_flatDiskFinset_succ_iff {F : Type*} [CommSemiring F] [Fintype F]
    [DecidableEq F] {m : ℕ} (x : Fin (2 * (m + 1)) → F) :
    x ∈ flatDiskFinset F (m + 1) ↔
      x ⟨m, by omega⟩ = ∑ i : Fin m, x ⟨i.val, by omega⟩ ^ 2 ∧
        x ⟨2 * m + 1, by omega⟩ =
          ∑ i : Fin m, x ⟨i.val, by omega⟩ * x ⟨(m + 1) + i.val, by omega⟩ := by
  simp only [flatDiskFinset, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨u, v, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [flatDiskLift_cast_mid, flatDiskLift_cast_first, dotProd_def, sq]
    · simp only [flatDiskLift_cast_last, flatDiskLift_cast_first, flatDiskLift_cast_second,
        dotProd_def]
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun i ↦ x ⟨i.val, by omega⟩, fun i ↦ x ⟨(m + 1) + i.val, by omega⟩, ?_⟩
    ext ⟨k, hk⟩
    by_cases hkm : k < m
    · simpa [hkm] using flatDiskLift_cast_first
        (fun i : Fin m ↦ x ⟨i.val, by omega⟩) (fun i : Fin m ↦ x ⟨(m + 1) +
            i.val, by omega⟩) ⟨k, hkm⟩
    · by_cases hk_eq : k = m
      · subst hk_eq
        rw [flatDiskLift_cast_mid, dotProd_def, h₁]
        exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
      · have hk_gt : m + 1 ≤ k := by omega
        by_cases hk_lt : k < 2 * m + 1
        · let i : Fin m := ⟨k - (m + 1), by omega⟩
          have hpos : (m + 1) + i.val = k := by simp [i]; omega
          have heq := flatDiskLift_cast_second
            (fun j : Fin m ↦ x ⟨j.val, by omega⟩) (fun j : Fin m ↦ x ⟨(m + 1) + j.val, by omega⟩) i
          simpa [hpos] using heq
        · have hk_last : k = 2 * m + 1 := by omega
          subst hk_last
          rw [flatDiskLift_cast_last, dotProd_def, h₂]

theorem mem_flatDiskFinset_iff {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 1 ≤ d) (x : Fin (2 * d) → F) :
    x ∈ flatDiskFinset F d ↔
      x ⟨d - 1, by omega⟩ = ∑ i : Fin (d - 1), x ⟨i.val, by omega⟩ ^ 2 ∧
        x ⟨2 * d - 1, by omega⟩ =
          ∑ i : Fin (d - 1), x ⟨i.val, by omega⟩ * x ⟨d + i.val, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact mem_flatDiskFinset_succ_iff (F := F) (m := m) x

@[simp] theorem card_flatDiskFinset_succ (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    (m : ℕ) :
    (flatDiskFinset F (m + 1)).card = Fintype.card F ^ (2 * m) := by
  rw [flatDiskFinset, Finset.card_image_of_injective _ flatDiskLift_injective,
    Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ← pow_add, two_mul]

@[simp] theorem card_flatDiskFinset (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 1 ≤ d) :
    (flatDiskFinset F d).card = Fintype.card F ^ (2 * d - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact card_flatDiskFinset_succ F m

theorem flatDiskFinset_nonempty (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    (d : ℕ) :
    (flatDiskFinset F d).Nonempty := by
  cases d with
  | zero => exact ⟨0, (mem_flatDiskFinset_zero_iff (0 : Fin (2 * 0) → F)).mpr rfl⟩
  | succ m =>
    rw [← Finset.card_pos, card_flatDiskFinset_succ]
    exact pow_pos Fintype.card_pos _

end FlatDiskDef

/-! ### 2. The Open Flat-Disk Restriction Conjecture and Convex-Hull Equivalence -/

section ConjectureAndGeometry

universe u in
/-- **Finite-field flat-disk restriction conjecture** in ambient dimension $2d$ ($d \ge 2$):
for every exponent pair $(p, r) \in [1, \infty]^2$ satisfying the volume condition
$(r^{-1}) \le (d - 1) / (2d)$ and the $(d - 1)$-plane Knapp condition
$(d - 1) p^{-1} + (d + 1) r^{-1} \le d - 1$, the extension best constants
$R^*_{V_d}(p \to r)$ are bounded uniformly over all finite fields $F$ of characteristic $\ne 2$
and all primitive additive characters $e$. -/
def FlatDiskRestrictionConjecture (d : ℕ) : Prop :=
  2 ≤ d →
    ∀ {p r : ℝ≥0∞}, 1 ≤ p → 1 ≤ r →
      (r⁻¹).toReal ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)) →
      ((d : ℝ) - 1) * (p⁻¹).toReal + ((d : ℝ) + 1) * (r⁻¹).toReal ≤ (d : ℝ) - 1 →
      ∃ C > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
        ringChar F ≠ 2 → ∀ (e : AddChar F ℂ), e.IsPrimitive →
          extensionBestConst e (flatDiskFinset F d) p r ≤ C

universe u in
@[simp] theorem FlatDiskRestrictionConjecture_def (d : ℕ) :
    FlatDiskRestrictionConjecture.{u} d ↔
      (2 ≤ d →
        ∀ {p r : ℝ≥0∞}, 1 ≤ p → 1 ≤ r →
          (r⁻¹).toReal ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)) →
          ((d : ℝ) - 1) * (p⁻¹).toReal + ((d : ℝ) + 1) * (r⁻¹).toReal ≤ (d : ℝ) - 1 →
          ∃ C > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
            ringChar F ≠ 2 → ∀ (e : AddChar F ℂ), e.IsPrimitive →
              extensionBestConst e (flatDiskFinset F d) p r ≤ C) :=
  Iff.rfl

private lemma mem_flatDiskConvexHull_iff {d : ℕ} (hd : 2 ≤ d) {x y : ℝ} :
    (0 ≤ x ∧ 0 ≤ y ∧ y ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)) ∧
        ((d : ℝ) - 1) * x + ((d : ℝ) + 1) * y ≤ (d : ℝ) - 1) ↔
      (x, y) ∈
        convexHull ℝ
          ({(0, 0),
            (0, ((d : ℝ) - 1) / (2 * (d : ℝ))),
            (((d : ℝ) - 1) / (2 * (d : ℝ)), ((d : ℝ) - 1) / (2 * (d : ℝ))),
            (1, 0)} : Set (ℝ × ℝ)) := by
  let α : ℝ := ((d : ℝ) - 1) / (2 * (d : ℝ))
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 1 := by
    dsimp [α]; rw [div_le_one (by positivity)]; linarith
  let S : Set (ℝ × ℝ) := {(0, 0), (0, α), (α, α), (1, 0)}
  constructor
  · rintro ⟨hx0, hy0, hyα, hlin⟩
    by_cases hxy : x ≤ y
    · let w₀ : ℝ := 1 - y / α
      let w₁ : ℝ := (y - x) / α
      let w₂ : ℝ := x / α
      have hw₀ : 0 ≤ w₀ := sub_nonneg.mpr ((div_le_one hα_pos).mpr hyα)
      have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr hxy) hα_pos.le
      have hw₂ : 0 ≤ w₂ := div_nonneg hx0 hα_pos.le
      have hwsum : w₀ + w₁ + w₂ = 1 := by dsimp [w₀, w₁, w₂]; field_simp [hα_pos.ne']; ring
      have hcomb : w₀ • (0, 0) + w₁ • (0, α) + w₂ • (α, α) = (x, y) := by
        ext <;> dsimp [w₀, w₁, w₂] <;> field_simp [hα_pos.ne'] <;> ring
      rw [← hcomb]
      have h0 : (0, 0) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have h1 : (0, α) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have h2 : (α, α) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hsum12 : w₁ + w₂ ≤ 1 := by linarith
      rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with h0sum | hpos_sum
      · have hw10 : w₁ = 0 := by linarith
        have hw20 : w₂ = 0 := by linarith
        have hw01 : w₀ = 1 := by linarith
        simpa [hw10, hw20, hw01] using h0
      · have h12 : (w₁ / (w₁ + w₂)) • (0, α) + (w₂ / (w₁ + w₂)) • (α, α) ∈
            convexHull ℝ S :=
          (convex_convexHull ℝ S) h1 h2 (div_nonneg hw₁ hpos_sum.le) (div_nonneg hw₂ hpos_sum.le)
            (by field_simp [hpos_sum.ne'])
        have hmain := (convex_convexHull ℝ S) h0 h12 hw₀ (add_nonneg hw₁ hw₂) (by linarith)
        have heq : w₀ • (0, 0) + (w₁ + w₂) •
              ((w₁ / (w₁ + w₂)) • (0, α) + (w₂ / (w₁ + w₂)) • (α, α)) =
            w₀ • (0, 0) + w₁ • (0, α) + w₂ • (α, α) := by
          ext <;> dsimp <;> field_simp [hpos_sum.ne'] <;> ring
        exact heq ▸ hmain
    · have hyx : y ≤ x := (not_le.mp hxy).le
      let c₁ : ℝ := y / α
      let c₂ : ℝ := x - y
      let c₀ : ℝ := 1 - c₁ - c₂
      have hc₁ : 0 ≤ c₁ := div_nonneg hy0 hα_pos.le
      have hc₂ : 0 ≤ c₂ := sub_nonneg.mpr hyx
      have hc₀ : 0 ≤ c₀ := by
        dsimp [c₀, c₁, c₂, α]
        have hdiv : ((d : ℝ) - 1) * x + ((d : ℝ) + 1) * y ≤ (d : ℝ) - 1 := hlin
        have hcalc : 1 - y / (((d : ℝ) - 1) / (2 * (d : ℝ))) - (x - y) =
            ((d : ℝ) - 1 - (((d : ℝ) - 1) * x + ((d : ℝ) + 1) * y)) / ((d : ℝ) - 1) := by
          field_simp [hdm1_pos.ne', hd_pos.ne']; ring
        rw [hcalc]
        exact div_nonneg (sub_nonneg.mpr hdiv) hdm1_pos.le
      have hcomb : c₀ • (0, 0) + c₁ • (α, α) + c₂ • (1, 0) = (x, y) := by
        ext <;> dsimp [c₀, c₁, c₂] <;> field_simp [hα_pos.ne'] <;> ring
      rw [← hcomb]
      have h0 : (0, 0) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have h1 : (α, α) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have h2 : (1, 0) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      rcases eq_or_lt_of_le (add_nonneg hc₁ hc₂) with h0sum | hpos_sum
      · have hc10 : c₁ = 0 := by linarith
        have hc20 : c₂ = 0 := by linarith
        have hc01 : c₀ = 1 := by linarith
        simpa [hc10, hc20, hc01] using h0
      · have h12 : (c₁ / (c₁ + c₂)) • (α, α) + (c₂ / (c₁ + c₂)) • (1, 0) ∈
            convexHull ℝ S :=
          (convex_convexHull ℝ S) h1 h2 (div_nonneg hc₁ hpos_sum.le) (div_nonneg hc₂ hpos_sum.le)
            (by field_simp [hpos_sum.ne'])
        have hmain := (convex_convexHull ℝ S) h0 h12 hc₀ (add_nonneg hc₁ hc₂)
          (by dsimp [c₀]; ring)
        have heq : c₀ • (0, 0) + (c₁ + c₂) •
              ((c₁ / (c₁ + c₂)) • (α, α) + (c₂ / (c₁ + c₂)) • (1, 0)) =
            c₀ • (0, 0) + c₁ • (α, α) + c₂ • (1, 0) := by
          ext <;> dsimp <;> field_simp [hpos_sum.ne'] <;> ring
        exact heq ▸ hmain
  · intro hmem
    let T : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ α ∧
      ((d : ℝ) - 1) * p.1 + ((d : ℝ) + 1) * p.2 ≤ (d : ℝ) - 1}
    have hT_conv : Convex ℝ T := by
      rintro ⟨x₁, y₁⟩ ⟨hx1, hy1, hya1, hl1⟩ ⟨x₂, y₂⟩ ⟨hx2, hy2, hya2, hl2⟩ a b ha hb hab
      simp only [T, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at hx1 hy1 hya1 hl1 hx2 hy2 hya2 hl2 ⊢
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hST : S ⊆ T := by
      rintro p (rfl | rfl | rfl | rfl)
      · exact ⟨le_rfl, le_rfl, hα_pos.le, by dsimp [T]; linarith⟩
      · refine ⟨le_rfl, hα_pos.le, le_rfl, ?_⟩
        dsimp [α]
        rw [mul_zero, zero_add, div_eq_mul_inv, mul_left_comm]
        have hle1 : ((d : ℝ) + 1) * (2 * (d : ℝ))⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
        nlinarith
      · refine ⟨hα_pos.le, hα_pos.le, le_rfl, ?_⟩
        dsimp [α]; field_simp [hd_pos.ne']; ring_nf; linarith
      · exact ⟨zero_le_one, le_rfl, hα_pos.le, by dsimp [T]; linarith⟩
    exact convexHull_min hST hT_conv hmem

universe u in
/-- **Convex-hull equivalence for the flat-disk conjecture**: for $d \ge 2$ ($n = 2 d$,
$(n - 2)/(2n) = (d - 1)/(2d)$), `FlatDiskRestrictionConjecture d` holds if and only if uniform
extension bounds hold whenever $(1/p, 1/r)$ lies in the convex hull of
$(0, 0)$, $(0, \frac{d-1}{2d})$, $(\frac{d-1}{2d}, \frac{d-1}{2d})$, and $(1, 0)$. -/
theorem flatDiskRestrictionConjecture_iff_necessary_conds {d : ℕ} (hd : 2 ≤ d) :
    FlatDiskRestrictionConjecture.{u} d ↔
      ∀ {p r : ℝ≥0∞}, 1 ≤ p → 1 ≤ r →
        (((p⁻¹).toReal, (r⁻¹).toReal) ∈
          convexHull ℝ
            ({(0, 0),
              (0, ((d : ℝ) - 1) / (2 * (d : ℝ))),
              (((d : ℝ) - 1) / (2 * (d : ℝ)), ((d : ℝ) - 1) / (2 * (d : ℝ))),
              (1, 0)} : Set (ℝ × ℝ))) →
        ∃ C > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
          ringChar F ≠ 2 → ∀ (e : AddChar F ℂ), e.IsPrimitive →
            extensionBestConst e (flatDiskFinset F d) p r ≤ C := by
  rw [FlatDiskRestrictionConjecture_def]
  refine ⟨fun h {p r} hp hr hconv ↦ ?_, fun h _ {p r} hp hr h1 h2 ↦ ?_⟩
  · have hmem := (mem_flatDiskConvexHull_iff hd).mpr hconv
    exact h hd hp hr hmem.2.2.1 hmem.2.2.2
  · exact h hp hr ((mem_flatDiskConvexHull_iff hd).mp
      ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, h1, h2⟩)

private lemma flatDiskLift_zero_add {F : Type*} [CommSemiring F] {m : ℕ}
    (v₁ v₂ : Fin m → F) :
    flatDiskLift (0 : Fin m → F) (v₁ + v₂) = flatDiskLift 0 v₁ + flatDiskLift 0 v₂ := by
  ext ⟨k, hk⟩
  by_cases hkm : k < m
  · have hk' : (⟨k, hk⟩ : Fin (2 * (m + 1))) = ⟨(⟨k, hkm⟩ : Fin m).val, by omega⟩ := rfl
    rw [Pi.add_apply, hk', flatDiskLift_cast_first, flatDiskLift_cast_first,
      flatDiskLift_cast_first, Pi.zero_apply, add_zero]
  · by_cases hk_eq : k = m
    · subst hk_eq
      rw [Pi.add_apply, flatDiskLift_cast_mid, flatDiskLift_cast_mid, flatDiskLift_cast_mid,
        dotProd_zero_left, add_zero]
    · by_cases hk_lt : k < 2 * m + 1
      · let i : Fin m := ⟨k - (m + 1), by omega⟩
        have hpos : (m + 1) + i.val = k := by simp [i]; omega
        have hk' : (⟨k, hk⟩ : Fin (2 * (m + 1))) = ⟨(m + 1) + i.val, by omega⟩ := by
          ext; exact hpos.symm
        rw [Pi.add_apply, hk', flatDiskLift_cast_second, flatDiskLift_cast_second,
          flatDiskLift_cast_second, Pi.add_apply]
      · have hk_last : k = 2 * m + 1 := by omega
        subst hk_last
        rw [Pi.add_apply, flatDiskLift_cast_last, flatDiskLift_cast_last, flatDiskLift_cast_last,
          dotProd_zero_left, dotProd_zero_left, dotProd_zero_left, add_zero]

private lemma flatDiskLift_zero_smul {F : Type*} [CommSemiring F] {m : ℕ}
    (c : F) (v : Fin m → F) :
    flatDiskLift (0 : Fin m → F) (c • v) = c • flatDiskLift 0 v := by
  ext ⟨k, hk⟩
  by_cases hkm : k < m
  · have hk' : (⟨k, hk⟩ : Fin (2 * (m + 1))) = ⟨(⟨k, hkm⟩ : Fin m).val, by omega⟩ := rfl
    rw [Pi.smul_apply, smul_eq_mul, hk', flatDiskLift_cast_first, flatDiskLift_cast_first,
      Pi.zero_apply, mul_zero]
  · by_cases hk_eq : k = m
    · subst hk_eq
      rw [Pi.smul_apply, smul_eq_mul, flatDiskLift_cast_mid, flatDiskLift_cast_mid,
        dotProd_zero_left, mul_zero]
    · by_cases hk_lt : k < 2 * m + 1
      · let i : Fin m := ⟨k - (m + 1), by omega⟩
        have hpos : (m + 1) + i.val = k := by simp [i]; omega
        have hk' : (⟨k, hk⟩ : Fin (2 * (m + 1))) = ⟨(m + 1) + i.val, by omega⟩ := by
          ext; exact hpos.symm
        rw [Pi.smul_apply, smul_eq_mul, hk', flatDiskLift_cast_second, flatDiskLift_cast_second,
          Pi.smul_apply, smul_eq_mul]
      · have hk_last : k = 2 * m + 1 := by omega
        subst hk_last
        rw [Pi.smul_apply, smul_eq_mul, flatDiskLift_cast_last, flatDiskLift_cast_last,
          dotProd_zero_left, dotProd_zero_left, mul_zero]

universe u in
/-- **Necessity of the conjectured exponent region**: for $d \ge 2$ and $1 \le p, r \le \infty$,
any uniform-in-$q$ extension bound on $V_d \subseteq F^{2d}$ across finite fields of
characteristic $\ne 2$ forces both the volume condition $1/r \le (d - 1)/(2d)$ and the
$(d - 1)$-plane Knapp condition $(d - 1)/p + (d + 1)/r \le d - 1$. -/
theorem necessary_conds_of_uniform_flatDisk_extensionBestConst {d : ℕ} (hd : 2 ≤ d)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hunif : ∃ C > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ (e : AddChar F ℂ), e.IsPrimitive →
        extensionBestConst e (flatDiskFinset F d) p r ≤ C) :
    (r⁻¹).toReal ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)) ∧
      ((d : ℝ) - 1) * (p⁻¹).toReal + ((d : ℝ) + 1) * (r⁻¹).toReal ≤ (d : ℝ) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hm1 : 1 ≤ m := by omega
  obtain ⟨C, hC, hbound⟩ := hunif
  have hnec := necessary_exponents_of_uniform_extensionBestConst (n := 2 * (m + 1))
    (s := (2 * m : ℝ)) (k := (m : ℝ)) (C := C)
    (by exact_mod_cast hm1) (by exact_mod_cast (by omega : m ≤ 2 * m)) hC hp hr fun N ↦ ?_
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have h1 : (r⁻¹).toReal ≤ ((m + 1 : ℕ) - 1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by
      have hA : (r⁻¹).toReal * ((2 * (m + 1) : ℕ) : ℝ) ≤ (2 * m : ℝ) / 2 := hnec.1
      push_cast at hA ⊢
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h2 : (((m + 1 : ℕ) : ℝ) - 1) * (p⁻¹).toReal +
          (((m + 1 : ℕ) : ℝ) + 1) * (r⁻¹).toReal ≤ ((m + 1 : ℕ) : ℝ) - 1 := by
      have hB : (r⁻¹).toReal * ((2 * (m + 1) : ℕ) - (m : ℝ)) ≤
          (1 - (p⁻¹).toReal) * ((2 * m : ℝ) - m) := hnec.2
      push_cast at hB ⊢
      linarith
    exact ⟨h1, h2⟩
  · obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max N 3)
    have hfact : Fact q.Prime := ⟨hq_prime⟩
    let φ : ULift.{u} (ZMod q) ≃+* ZMod q := ULift.ringEquiv
    have hq_card : Fintype.card (ULift.{u} (ZMod q)) = q := by simp
    have hchar : ringChar (ULift.{u} (ZMod q)) ≠ 2 := by
      intro h2
      have hcp : CharP (ULift.{u} (ZMod q)) 2 := ringChar.eq_iff.mp h2
      have hcast : ((2 : ℕ) : ULift.{u} (ZMod q)) = 0 := @CharP.cast_eq_zero _ _ 2 hcp
      have h11 : (1 + 1 : ULift.{u} (ZMod q)) = 0 := by
        simpa [one_add_one_eq_two] using hcast
      have hz11 : (1 + 1 : ZMod q) = 0 := congrArg ULift.down h11
      have hz : ((2 : ℕ) : ZMod q) = 0 := by
        simpa [one_add_one_eq_two] using hz11
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
      have h3 : 3 ≤ q := (le_max_right N 3).trans hq_ge
      have hqle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    let e : AddChar (ULift.{u} (ZMod q)) ℂ :=
      (ZMod.stdAddChar (N := q)).compAddMonoidHom φ.toAddMonoidHom
    have he : e.IsPrimitive := by
      intro a ha
      have ha' : φ a ≠ 0 := fun h ↦ ha (φ.injective (h.trans (map_zero φ).symm))
      have hne := ZMod.isPrimitive_stdAddChar q ha'
      intro h1
      apply hne
      ext x
      have hx := DFunLike.congr_fun h1 (φ.symm x)
      simpa [e, AddChar.mulShift_apply, map_mul] using hx
    let lin : (Fin m → ULift.{u} (ZMod q)) →ₗ[ULift.{u} (ZMod q)]
        (Fin (2 * (m + 1)) → ULift.{u} (ZMod q)) :=
      { toFun := fun v ↦ flatDiskLift 0 v
        map_add' := fun v₁ v₂ ↦ flatDiskLift_zero_add v₁ v₂
        map_smul' := fun c v ↦ flatDiskLift_zero_smul c v }
    let W : Submodule (ULift.{u} (ZMod q)) (Fin (2 * (m + 1)) → ULift.{u} (ZMod q)) :=
      LinearMap.range lin
    let H : Finset (Fin (2 * (m + 1)) → ULift.{u} (ZMod q)) :=
      Finset.univ.image fun v : Fin m → ULift.{u} (ZMod q) ↦ flatDiskLift 0 v
    refine ⟨ULift.{u} (ZMod q), inferInstance, inferInstance, e,
      flatDiskFinset (ULift.{u} (ZMod q)) (m + 1), W, 0, H, he,
      by rw [hq_card]; exact (le_max_left N 3).trans hq_ge, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_flatDiskFinset_succ, hq_card, Nat.cast_pow, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    · intro x
      simp only [H, W, lin, sub_zero, Finset.mem_image, Finset.mem_univ, true_and,
        LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk]
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
      simp only [flatDiskFinset, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
        Prod.exists]
      exact ⟨0, v, rfl⟩
    · have hH_inj : Function.Injective (fun v : Fin m → ULift.{u} (ZMod q) ↦ flatDiskLift 0 v) :=
        fun v₁ v₂ h ↦ funext fun i ↦ by
          have hi := congrFun h ⟨(m + 1) + i.val, by omega⟩
          simpa [flatDiskLift_cast_second] using hi
      rw [Finset.card_image_of_injective _ hH_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, hq_card, Nat.cast_pow, ← Real.rpow_natCast]
    · convert hbound (ULift.{u} (ZMod q)) hchar e he

end ConjectureAndGeometry

/-! ### 3. Reduction to the Diagonal Endpoint via Riesz--Thorin Interpolation -/

section EndpointInterpolation

private lemma extensionBestConst_one_top_le_one {F : Type*} [CommRing F] [Fintype F] {n : ℕ}
    (e : AddChar F ℂ) {V : Finset (Fin n → F)} (hV : V.Nonempty) :
    extensionBestConst e V 1 ⊤ ≤ 1 := by
  rw [extensionBestConst_le_iff e hV le_rfl le_top zero_le_one]
  intro f
  rw [one_mul, ambientLpNorm_top_le_iff _ (varietyLpNorm_nonneg V 1 f)]
  intro m
  rw [varietyExt_def, norm_mul, norm_inv, Complex.norm_natCast, varietyLpNorm_one]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, norm_addChar_eq_one, mul_one]

universe u in
/-- **Riesz--Thorin reduction to the diagonal endpoint (standard Lean axioms)**: for $d \ge 2$, if
the single diagonal extension estimate $R^*_{V_d}\bigl(\tfrac{2d}{d-1} \to \tfrac{2d}{d-1}\bigr)
\le C$ holds uniformly over finite fields $F$ of characteristic $\ne 2$, then
`FlatDiskRestrictionConjecture d` holds across the entire conjectured trapezium. -/
theorem flatDiskRestrictionConjecture_of_endpoint {d : ℕ} (hd : 2 ≤ d)
    (hend : ∃ C > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ (e : AddChar F ℂ), e.IsPrimitive →
        extensionBestConst e (flatDiskFinset F d)
          (ENNReal.ofReal ((2 * (d : ℝ)) / ((d : ℝ) - 1)))
          (ENNReal.ofReal ((2 * (d : ℝ)) / ((d : ℝ) - 1))) ≤ C) :
    FlatDiskRestrictionConjecture.{u} d := by
  obtain ⟨C, hC, hbound⟩ := hend
  intro _ p r hp hr hr_vol hknapp
  let α : ℝ := ((d : ℝ) - 1) / (2 * (d : ℝ))
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt1 : α < 1 := by dsimp [α]; rw [div_lt_one (by positivity)]; linarith
  let pₑ : ℝ≥0∞ := ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 1))
  have hpₑ_ge1 : 1 ≤ pₑ := by
    refine ENNReal.one_le_ofReal.mpr ?_
    rw [one_le_div hdm1_pos]; linarith
  have hpₑ_inv : pₑ⁻¹ = ENNReal.ofReal α := by
    dsimp [pₑ, α]
    rw [← ENNReal.ofReal_inv_of_pos (div_pos (by positivity) hdm1_pos), inv_div]
  have hpₑ_inv_toReal : (pₑ⁻¹).toReal = α := by
    rw [hpₑ_inv, ENNReal.toReal_ofReal hα_pos.le]
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun F _ _ _ hchar e he ↦ ?_⟩
  let V := flatDiskFinset F d
  have hV : V.Nonempty := flatDiskFinset_nonempty F d
  have hendF : extensionBestConst e V pₑ pₑ ≤ C := hbound F hchar e he
  by_cases hr_top : r = ⊤
  · subst hr_top
    have h1 := (extensionBestConst_anti_left e hV le_rfl hp le_top).trans
      (extensionBestConst_one_top_le_one e hV)
    exact h1.trans (le_max_right C 1)
  · have hr_le : pₑ ≤ r := by
      rw [← ENNReal.inv_le_inv, ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (by
        intro h0; simp [h0] at hr)), hpₑ_inv]
      exact ENNReal.ofReal_le_ofReal hr_vol
    by_cases hp_ge : pₑ ≤ p
    · exact ((extensionBestConst_anti_left e hV hpₑ_ge1 hp_ge hr).trans
        (extensionBestConst_anti_right e hV hpₑ_ge1 hpₑ_ge1 hr_le)).trans
        (hendF.trans (le_max_left C 1))
    · let θ : ℝ := (r⁻¹).toReal / α
      have hθ0 : 0 ≤ θ := div_nonneg ENNReal.toReal_nonneg hα_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hα_pos).mpr hr_vol
      let x' : ℝ := (1 - θ) * 1 + θ * α
      have hx'_pos : 0 < x' := by
        have : α ≤ x' := by
          dsimp [x']; nlinarith [hα_lt1]
        exact lt_of_lt_of_le hα_pos this
      have hx'_le1 : x' ≤ 1 := by
        dsimp [x']; nlinarith [hα_lt1]
      let p' : ℝ≥0∞ := (ENNReal.ofReal x')⁻¹
      have hp'_ge1 : 1 ≤ p' := by
        dsimp [p']
        rw [ENNReal.one_le_inv]
        exact ENNReal.ofReal_le_one.mpr hx'_le1
      have hp'_le_p : p' ≤ p := by
        rw [← ENNReal.inv_le_inv]
        dsimp [p']
        rw [inv_inv, ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp).ne')]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcalc : x' = 1 - ((d : ℝ) + 1) / ((d : ℝ) - 1) * (r⁻¹).toReal := by
          dsimp [x', θ, α]
          field_simp [hdm1_pos.ne', hd_pos.ne']; ring
        rw [hcalc]
        have hknapp' : (p⁻¹).toReal ≤ 1 - ((d : ℝ) + 1) / ((d : ℝ) - 1) * (r⁻¹).toReal := by
          rw [le_sub_iff_add_le, div_mul_eq_mul_div, ← mul_le_mul_iff_of_pos_left hdm1_pos]
          have : ((d : ℝ) - 1) * ((p⁻¹).toReal + ((d : ℝ) + 1) * (r⁻¹).toReal / ((d : ℝ) - 1)) =
              ((d : ℝ) - 1) * (p⁻¹).toReal + ((d : ℝ) + 1) * (r⁻¹).toReal := by
            field_simp [hdm1_pos.ne']
          linarith
        exact hknapp'
      have hp'_inv_eq : p'⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ +
          ENNReal.ofReal θ * pₑ⁻¹ := by
        dsimp [p']
        rw [inv_inv, inv_one, mul_one, hpₑ_inv, ← ENNReal.ofReal_mul hθ0,
          ← ENNReal.ofReal_add (sub_nonneg.mpr hθ1) (mul_nonneg hθ0 hα_pos.le)]
        congr 1; dsimp [x']; ring
      have hr_inv_eq : r⁻¹ = ENNReal.ofReal (1 - θ) * (⊤ : ℝ≥0∞)⁻¹ +
          ENNReal.ofReal θ * pₑ⁻¹ := by
        rw [ENNReal.inv_top, mul_zero, zero_add, hpₑ_inv, ← ENNReal.ofReal_mul hθ0,
          ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hr).ne')]
        congr 1; dsimp [θ]; field_simp [hα_pos.ne']
      have hinterp := extensionBestConst_interpolate_le e hV le_rfl hpₑ_ge1 le_top hpₑ_ge1
        ⟨hθ0, hθ1⟩ hp'_inv_eq hr_inv_eq
      have h1top := extensionBestConst_one_top_le_one e hV
      have hC_le : extensionBestConst e V 1 ⊤ ^ (1 - θ) *
            extensionBestConst e V pₑ pₑ ^ θ ≤ max C 1 := by
        have hpow1 : extensionBestConst e V 1 ⊤ ^ (1 - θ) ≤ 1 :=
          Real.rpow_le_one (extensionBestConst_nonneg _ _ _ _) h1top (sub_nonneg.mpr hθ1)
        have hpow2 : extensionBestConst e V pₑ pₑ ^ θ ≤ (max C 1) ^ (1 : ℝ) := by
          have h1 : extensionBestConst e V pₑ pₑ ^ θ ≤ (max C 1) ^ θ :=
            Real.rpow_le_rpow (extensionBestConst_nonneg _ _ _ _) (hendF.trans (le_max_left C 1))
              hθ0
          have h2 : (max C 1) ^ θ ≤ (max C 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_max_right C 1) hθ1
          exact h1.trans h2
        rw [Real.rpow_one] at hpow2
        calc
          extensionBestConst e V 1 ⊤ ^ (1 - θ) * extensionBestConst e V pₑ pₑ ^ θ
            ≤ 1 * max C 1 := mul_le_mul hpow1 hpow2 (Real.rpow_nonneg
                (extensionBestConst_nonneg _ _ _ _) _) zero_le_one
          _ = max C 1 := one_mul _
      exact ((extensionBestConst_anti_left e hV hp'_ge1 hp'_le_p hr).trans
        hinterp).trans hC_le

end EndpointInterpolation

/-! ### 4. Concrete Witnesses on `flatDiskFinset (ZMod 3) 2` -/

section ZMod3Witnesses

theorem card_flatDiskFinset_zmod3 : (flatDiskFinset (ZMod 3) 2).card = 9 := by
  rw [card_flatDiskFinset _ (by norm_num), ZMod.card]
  norm_num

private lemma extensionBestConst_two_two_le {F : Type*} [CommRing F] [Fintype F] {n : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) {V : Finset (Fin n → F)} (hV : V.Nonempty) :
    extensionBestConst e V 2 2 ≤ ((Fintype.card F : ℝ) ^ n / (V.card : ℝ)) ^ (1 / 2 : ℝ) := by
  have heq := extensionBestConst_eq_restrictionBestConst e hV
    ENNReal.HolderConjugate.instTwoTwo ENNReal.HolderConjugate.instTwoTwo
  rw [heq, restrictionBestConst_le_iff e V (by norm_num) (by norm_num) (by positivity)]
  intro g
  have hV_pos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  have hsq : varietyLpNorm V 2 (varietyFourier e g) ^ 2 ≤
      ((Fintype.card F : ℝ) ^ n / (V.card : ℝ)) * ambientLpNorm 2 g ^ 2 := by
    rw [varietyLpNorm_two_sq, ambientLpNorm_two_sq, inv_mul_eq_div, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right hV_pos]
    calc
      ∑ x ∈ V, ‖varietyFourier e g x‖ ^ 2
        ≤ ∑ x : Fin n → F, ‖varietyFourier e g x‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = (Fintype.card F : ℝ) ^ n * ∑ m : Fin n → F, ‖g m‖ ^ 2 :=
          sum_norm_varietyFourier_sq he g
  have hsqrt : varietyLpNorm V 2 (varietyFourier e g) ≤
      ((Fintype.card F : ℝ) ^ n / (V.card : ℝ)) ^ (1 / 2 : ℝ) * ambientLpNorm 2 g := by
    rw [← Real.sqrt_eq_rpow]
    have hsq' : varietyLpNorm V 2 (varietyFourier e g) ^ 2 ≤
        (Real.sqrt ((Fintype.card F : ℝ) ^ n / (V.card : ℝ)) * ambientLpNorm 2 g) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hsq
    nlinarith [varietyLpNorm_nonneg V 2 (varietyFourier e g),
      mul_nonneg (Real.sqrt_nonneg ((Fintype.card F : ℝ) ^ n / (V.card : ℝ)))
        (ambientLpNorm_nonneg 2 g)]
  exact hsqrt

/-- Non-degeneracy witness at the conjectured critical endpoint $(p, r) = (4, 4)$ on the
four-dimensional flat disk $V_2 \subseteq \mathbb{F}_3^4$:
$1 \le R^*_{V_2}(4 \to 4) \le \sqrt{3}$ under standard Lean axioms. -/
theorem extensionBestConst_flatDiskFinset_zmod3 :
    1 ≤ extensionBestConst (ZMod.stdAddChar (N := 3)) (flatDiskFinset (ZMod 3) 2) 4 4 ∧
      extensionBestConst (ZMod.stdAddChar (N := 3)) (flatDiskFinset (ZMod 3) 2) 4 4 ≤
        Real.sqrt 3 := by
  have hV : (flatDiskFinset (ZMod 3) 2).Nonempty := flatDiskFinset_nonempty (ZMod 3) 2
  have hge : 1 ≤ extensionBestConst (ZMod.stdAddChar (N := 3)) (flatDiskFinset (ZMod 3) 2) 4 4 := by
    have hv := extensionBestConst_ge_volume_of_two_le (n := 4) (ZMod.isPrimitive_stdAddChar 3) hV
      (p := 4) (r := 4) (by norm_num) (by norm_num) (by simp)
    have hpow : (Fintype.card (ZMod 3) : ℝ) ^ ((4 : ℝ) / (4 : ℝ≥0∞).toReal) *
        ((flatDiskFinset (ZMod 3) 2).card : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [ZMod.card, card_flatDiskFinset_zmod3, ENNReal.toReal_ofNat]
      norm_num
    exact hpow ▸ hv
  have hle : extensionBestConst (ZMod.stdAddChar (N := 3)) (flatDiskFinset (ZMod 3) 2) 4 4 ≤
      Real.sqrt 3 := by
    have h22 : extensionBestConst (ZMod.stdAddChar (N := 3)) (flatDiskFinset (ZMod 3) 2) 2 2 ≤
        3 := by
      have hb := extensionBestConst_two_two_le (n := 4) (ZMod.isPrimitive_stdAddChar 3) hV
      have heq : ((Fintype.card (ZMod 3) : ℝ) ^ 4 /
            ((flatDiskFinset (ZMod 3) 2).card : ℝ)) ^ (1 / 2 : ℝ) = 3 := by
        rw [ZMod.card, card_flatDiskFinset_zmod3]
        norm_num
      exact heq ▸ hb
    have h1top : extensionBestConst (ZMod.stdAddChar (N := 3)) (flatDiskFinset (ZMod 3) 2) 1 ⊤ ≤
        1 :=
      extensionBestConst_one_top_le_one (ZMod.stdAddChar (N := 3)) hV
    have h2top : extensionBestConst (ZMod.stdAddChar (N := 3)) (flatDiskFinset (ZMod 3) 2) 2 ⊤ ≤
        1 :=
      (extensionBestConst_anti_left _ hV le_rfl (by norm_num) le_top).trans h1top
    have h24 : extensionBestConst (ZMod.stdAddChar (N := 3)) (flatDiskFinset (ZMod 3) 2) 2 4 ≤
        Real.sqrt 3 := by
      have hp_inv : (2 : ℝ≥0∞)⁻¹ =
          ENNReal.ofReal (1 - (1 / 2 : ℝ)) * (2 : ℝ≥0∞)⁻¹ +
            ENNReal.ofReal (1 / 2 : ℝ) * (2 : ℝ≥0∞)⁻¹ := by
        norm_num
        rw [show (1 / 2 : ℝ) = ((2 : ℝ≥0∞)⁻¹).toReal by rw [ENNReal.toReal_inv]; norm_num]
        have hhalf : ENNReal.ofReal ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ≥0∞)⁻¹ :=
          ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (by norm_num))
        rw [hhalf]
        calc
          (2 : ℝ≥0∞)⁻¹ = 1 * (2 : ℝ≥0∞)⁻¹ := (one_mul _).symm
          _ = ((2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹) * (2 : ℝ≥0∞)⁻¹ := by
            rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]
          _ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := add_mul _ _ _
      have hr_inv : (4 : ℝ≥0∞)⁻¹ =
          ENNReal.ofReal (1 - (1 / 2 : ℝ)) * (2 : ℝ≥0∞)⁻¹ +
            ENNReal.ofReal (1 / 2 : ℝ) * (⊤ : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.inv_top, mul_zero, add_zero]
        norm_num
        have h4 : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
          rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          norm_num
        rw [h4, show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
          rw [show (1 / 2 : ℝ) = ((2 : ℝ≥0∞)⁻¹).toReal by rw [ENNReal.toReal_inv]; norm_num]
          exact ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (by norm_num))]
      have hinterp := extensionBestConst_interpolate_le (ZMod.stdAddChar (N := 3)) hV
        (by norm_num) (by norm_num) (by norm_num) le_top
        ⟨by norm_num, by norm_num⟩ hp_inv hr_inv
      have hpow : extensionBestConst (ZMod.stdAddChar (N := 3)) (flatDiskFinset (ZMod 3) 2) 2 2 ^
            (1 - (1 / 2 : ℝ)) *
          extensionBestConst (ZMod.stdAddChar (N := 3)) (flatDiskFinset (ZMod 3) 2) 2 ⊤ ^
            (1 / 2 : ℝ) ≤ Real.sqrt 3 := by
        have hp1 : extensionBestConst (ZMod.stdAddChar (N := 3)) (flatDiskFinset (ZMod 3) 2) 2 2 ^
              (1 - (1 / 2 : ℝ)) ≤ Real.sqrt 3 := by
          rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow (extensionBestConst_nonneg _ _ _ _) h22 (by norm_num)
        have hp2 : extensionBestConst (ZMod.stdAddChar (N := 3)) (flatDiskFinset (ZMod 3) 2) 2 ⊤ ^
              (1 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one (extensionBestConst_nonneg _ _ _ _) h2top (by norm_num)
        calc
          _ ≤ Real.sqrt 3 * 1 := mul_le_mul hp1 hp2
              (Real.rpow_nonneg (extensionBestConst_nonneg _ _ _ _) _) (Real.sqrt_nonneg 3)
          _ = Real.sqrt 3 := mul_one _
      exact hinterp.trans hpow
    exact (extensionBestConst_anti_left _ hV (by norm_num) (by norm_num) (by norm_num)).trans h24
  exact ⟨hge, hle⟩

end ZMod3Witnesses

end FiniteFieldRestriction
