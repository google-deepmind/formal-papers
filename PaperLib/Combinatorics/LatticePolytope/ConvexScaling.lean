module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Positivity

/-!
# Linear-Growth Convex Scaling Obstructions

Arbitrary-dimension obstructions to expressing linear-growth functions $f : \mathbb{N} \to
\mathbb{R}$ as nonnegative linear combinations of Ehrhart counts $\mathrm{ehr}_{C_j}(s) =
|s C_j \cap \mathbb{Z}^{\kappa_j}|$ of arbitrary convex sets $C_j \subseteq \mathbb{R}^{\kappa_j}$
(not assumed closed, bounded, or rational) with finite integer dilations.

## Main declarations

- `rationalDilationPoints` (+ `_def`, `_iff`, subset, and subsingleton bound APIs)
- `triangle_quadratic_lower_bound`, `not_linearIndependent_of_linear_growth`,
  `rationalDilationPoints_eq_line_of_linear_growth`,
  `collinear_rationalDilationPoints_of_linear_growth`
- `exists_primitive_direction`, `collinear_lattice_line_reduction`,
  `ehrCount_eq_ncard_of_line_correspondence`, `int_dilation_ncard_lower_bound_of_Icc`
- `convex_disjoint_int_subset_Ioo`, `ncard_int_mem_smul_translate`,
  `finite_int_mem_smul_of_subset_Ioo`, `finite_int_mem_smul_of_convex_disjoint_int`,
  `abs_ncard_int_mem_smul_sub_length_le_one`, `subsingleton_sdiff_int_mem_smul_succ`,
  `ncard_int_mem_smul_succ_le_of_subset_Ioo`, `ncard_int_mem_smul_succ_le_of_convex_disjoint_int`
- `convex_ehrCount_linear_growth_dichotomy`, `not_eq_pos_comb_convex_ehrCount`,
  `not_eq_convex_ehrCount`
-/

@[expose] public section

open scoped Pointwise

namespace LatticePolytope

/-! ### Private helpers -/

private lemma intCast_zsmul {κ : Type*} (k : ℤ) (z : κ → ℤ) :
    intCast (k • z) = (k : ℝ) • intCast z :=
  funext fun _ ↦ by simp only [intCast_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul]

private lemma exists_coord_ne_zero {κ : Type*} {v : κ → ℤ} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra h; push Not at h; exact hv (funext h)

private lemma ehrCount_empty_eq {κ : Type*} (q : ℕ) : ehrCount (∅ : Set (κ → ℝ)) q = 0 := by
  rw [ehrCount_def, show latticeSet (∅ : Set (κ → ℝ)) q = ∅ from Set.ext fun _ ↦ by
    simp only [mem_latticeSet, Set.smul_set_empty, Set.mem_empty_iff_false], Set.ncard_empty]

private lemma ncard_le_one_of_subsingleton {α : Type*} {s : Set α} (h : s.Subsingleton) :
    s.ncard ≤ 1 := by rcases h.eq_empty_or_singleton with rfl | ⟨_, rfl⟩ <;> simp

private lemma card_int_Icc_cast {a b : ℤ} (h : a ≤ b) :
    ((Finset.Icc a b).card : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
  rw [Int.card_Icc]
  have : (((b + 1 - a).toNat : ℕ) : ℝ) = (b : ℝ) + 1 - a := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ b + 1 - a)
  linarith

private lemma linear_lb_of_Icc_sub {S : Set ℤ} {a b : ℤ} {L : ℝ} (hL : L ≤ (b : ℝ) - a + 1)
    (hsub : a ≤ b → (Finset.Icc a b : Set ℤ) ⊆ S) (hfin : S.Finite) : L ≤ (S.ncard : ℝ) := by
  by_cases hord : a ≤ b
  · have h : ((Finset.Icc a b).card : ℝ) ≤ S.ncard := by
      exact_mod_cast (by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard (hsub hord) hfin)
    rw [card_int_Icc_cast hord] at h; linarith
  · have : (b : ℝ) ≤ (a : ℝ) - 1 := by exact_mod_cast (by omega : b ≤ a - 1)
    exact (by linarith : L ≤ 0).trans (Nat.cast_nonneg _)

private lemma mem_latticeSet_iff_inv_smul_mem {κ : Type*} {C : Set (κ → ℝ)} {s : ℕ}
    (hs : 0 < s) {z : κ → ℤ} : z ∈ latticeSet C s ↔ ((s : ℝ)⁻¹) • intCast z ∈ C := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [mem_latticeSet, Set.mem_smul_set]
  exact ⟨fun ⟨x, hx, hxz⟩ ↦ (show ((s : ℝ)⁻¹) • intCast z = x by
      rw [intCast_def, ← hxz, smul_smul, inv_mul_cancel₀ hs0, one_smul]) ▸ hx,
    fun hz ↦ ⟨_, hz, by rw [smul_smul, mul_inv_cancel₀ hs0, one_smul, intCast_def]⟩⟩

/-! ### Rational dilation points and quadratic triangle growth -/

section RationalDilations

/-- Rational dilation points of $C \subseteq \mathbb{R}^\kappa$: vectors $s^{-1} z$ with $s > 0$
and $z \in L_s(C)$. -/
def rationalDilationPoints {κ : Type*} (C : Set (κ → ℝ)) : Set (κ → ℝ) :=
  {p | ∃ s : ℕ, 0 < s ∧ ∃ z ∈ latticeSet C s, p = ((s : ℝ)⁻¹) • intCast z}

/-- Definitional characterization of `LatticePolytope.rationalDilationPoints`. -/
theorem rationalDilationPoints_def {κ : Type*} (C : Set (κ → ℝ)) :
    rationalDilationPoints C =
      {p | ∃ s : ℕ, 0 < s ∧ ∃ z ∈ latticeSet C s, p = ((s : ℝ)⁻¹) • intCast z} := rfl

/-- Membership characterization for `LatticePolytope.rationalDilationPoints`. -/
@[simp, grind =] lemma mem_rationalDilationPoints_iff {κ : Type*} {C : Set (κ → ℝ)} {p : κ → ℝ} :
    p ∈ rationalDilationPoints C ↔
      ∃ s : ℕ, 0 < s ∧ ∃ z ∈ latticeSet C s, p = ((s : ℝ)⁻¹) • intCast z := Iff.rfl

/-- Equivalent characterization: $p \in C$ and $s \cdot p \in \mathbb{Z}^\kappa$ ($s > 0$). -/
theorem mem_rationalDilationPoints_iff_mem_and_smul {κ : Type*} {C : Set (κ → ℝ)} {p : κ → ℝ} :
    p ∈ rationalDilationPoints C ↔
      p ∈ C ∧ ∃ s : ℕ, 0 < s ∧ ∃ z : κ → ℤ, (s : ℝ) • p = intCast z := by
  refine ⟨fun ⟨s, hs, z, hz, hp⟩ ↦ ?_, fun ⟨hp, s, hs, z, hsz⟩ ↦ ?_⟩
  · subst hp; exact ⟨(mem_latticeSet_iff_inv_smul_mem hs).mp hz, s, hs, z, by
      rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hs.ne'), one_smul]⟩
  · have hpinv : ((s : ℝ)⁻¹) • intCast z = p := by
      rw [← hsz, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hs.ne'), one_smul]
    exact ⟨s, hs, z, (mem_latticeSet_iff_inv_smul_mem hs).mpr (hpinv ▸ hp), hpinv.symm⟩

/-- Every rational dilation point of $C$ belongs to $C$. -/
theorem rationalDilationPoints_subset {κ : Type*} (C : Set (κ → ℝ)) :
    rationalDilationPoints C ⊆ C := fun _ hp ↦ (mem_rationalDilationPoints_iff_mem_and_smul.mp hp).1

/-- If `rationalDilationPoints C` is a subsingleton, then $\mathrm{ehr}_C(s) \le 1$ for all $s$. -/
theorem ehrCount_le_one_of_subsingleton_rationalDilationPoints {κ : Type*} {C : Set (κ → ℝ)}
    (hsub : (rationalDilationPoints C).Subsingleton) (s : ℕ) : ehrCount C s ≤ 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · rw [ehrCount_empty_eq]; exact Nat.zero_le 1
    · rw [ehrCount_zero hne]
  · rw [ehrCount_def]
    refine ncard_le_one_of_subsingleton fun z₁ hz₁ z₂ hz₂ ↦ intCast_injective ?_
    simpa only [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hs.ne'), one_smul] using
      congrArg ((s : ℝ) • ·) (hsub ⟨s, hs, z₁, hz₁, rfl⟩ ⟨s, hs, z₂, hz₂, rfl⟩)

private lemma two_mul_sum_range_sub (t : ℕ) :
    2 * ∑ a ∈ Finset.range (t + 1), (t + 1 - a) = (t + 1) * (t + 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ']; simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]; linarith

private lemma convex_three_comb {κ : Type*} {C : Set (κ → ℝ)} (hC : Convex ℝ C)
    {p₀ p₁ p₂ : κ → ℝ} (hp₀ : p₀ ∈ C) (hp₁ : p₁ ∈ C) (hp₂ : p₂ ∈ C)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1) :
    α • p₀ + β • p₁ + γ • p₂ ∈ C := by
  by_cases hbc : β + γ = 0
  · simpa only [show α = 1 by linarith, show β = 0 by linarith, show γ = 0 by linarith,
      one_smul, zero_smul, add_zero] using hp₀
  · have hpos : 0 < β + γ := lt_of_le_of_ne (add_nonneg hβ hγ) (Ne.symm hbc)
    convert hC hp₀ (hC hp₁ hp₂ (div_nonneg hβ hpos.le) (div_nonneg hγ hpos.le)
      (by rw [← add_div, div_self hbc])) hα hpos.le (by linarith) using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc, mul_div_cancel₀ _ hbc, add_assoc]

/-- **Quadratic triangle lower bound**: if a convex set $C \subseteq \mathbb{R}^\kappa$ contains
three rational dilation points $p_0, p_1, p_2$ with $p_1 - p_0$ and $p_2 - p_0$ linearly
independent over $\mathbb{R}$, then there exists $D > 0$ such that for every $t \in \mathbb{N}$
with $L_{tD}(C)$ finite, $\mathrm{ehr}_C(tD) \ge \frac{(t + 1)(t + 2)}{2}$. -/
theorem triangle_quadratic_lower_bound {κ : Type*} {C : Set (κ → ℝ)} (hC : Convex ℝ C)
    {p₀ p₁ p₂ : κ → ℝ} (hp₀ : p₀ ∈ rationalDilationPoints C) (hp₁ : p₁ ∈ rationalDilationPoints C)
    (hp₂ : p₂ ∈ rationalDilationPoints C) (hli : LinearIndependent ℝ ![p₁ - p₀, p₂ - p₀]) :
    ∃ D : ℕ, 0 < D ∧ ∀ t : ℕ, (latticeSet C (t * D)).Finite →
      (t + 1) * (t + 2) / 2 ≤ ehrCount C (t * D) := by
  classical
  rcases mem_rationalDilationPoints_iff_mem_and_smul.mp hp₀ with ⟨hp₀C, s₀, hs₀, z₀, hz₀⟩
  rcases mem_rationalDilationPoints_iff_mem_and_smul.mp hp₁ with ⟨hp₁C, s₁, hs₁, z₁, hz₁⟩
  rcases mem_rationalDilationPoints_iff_mem_and_smul.mp hp₂ with ⟨hp₂C, s₂, hs₂, z₂, hz₂⟩
  let D : ℕ := s₀ * s₁ * s₂
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos hs₀ hs₁) hs₂
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hscale : ∀ (s : ℕ) (z : κ → ℤ) (p : κ → ℝ), (s : ℝ) • p = intCast z → ∀ m : ℕ, m * s = D →
      intCast (m • z) = (D : ℝ) • p := fun s z p hsp m hm ↦ by
    rw [intCast_smul_nat, ← hsp, smul_smul]; congr 1; exact_mod_cast hm
  let u₀ := (s₁ * s₂) • z₀; let u₁ := (s₀ * s₂) • z₁; let u₂ := (s₀ * s₁) • z₂
  have hu₀ : intCast u₀ = (D : ℝ) • p₀ := hscale s₀ z₀ p₀ hz₀ (s₁ * s₂) (by dsimp [D]; ring)
  have hu₁ : intCast u₁ = (D : ℝ) • p₁ := hscale s₁ z₁ p₁ hz₁ (s₀ * s₂) (by dsimp [D]; ring)
  have hu₂ : intCast u₂ = (D : ℝ) • p₂ := hscale s₂ z₂ p₂ hz₂ (s₀ * s₁) rfl
  refine ⟨D, hD, fun t hfin ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Nat.zero_mul, ehrCount_zero ⟨p₀, hp₀C⟩]
  · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    let tri : Finset (Σ _ : ℕ, ℕ) := (Finset.range (t + 1)).sigma fun a ↦ Finset.range (t + 1 - a)
    have htri : tri.card = (t + 1) * (t + 2) / 2 := by
      rw [Finset.card_sigma]; simp only [Finset.card_range]
      have := two_mul_sum_range_sub t; omega
    let φ : (Σ _ : ℕ, ℕ) → (κ → ℤ) := fun ab ↦ (t - ab.1 - ab.2) • u₀ + ab.1 • u₁ + ab.2 • u₂
    have hmem : ∀ ab ∈ tri, φ ab ∈ latticeSet C (t * D) := fun ab hab ↦ by
      simp only [tri, Finset.mem_sigma, Finset.mem_range] at hab
      have hsum : ((t - ab.1 - ab.2 : ℕ) : ℝ) / t + (ab.1 : ℝ) / t + (ab.2 : ℝ) / t = 1 := by
        rw [← add_div, ← add_div, div_eq_one_iff_eq ht_pos.ne']
        exact_mod_cast (by omega : (t - ab.1 - ab.2) + ab.1 + ab.2 = t)
      refine mem_latticeSet.mpr (Set.mem_smul_set.mpr ⟨_, convex_three_comb hC hp₀C hp₁C hp₂C
        (by positivity) (by positivity) (by positivity) hsum, ?_⟩)
      rw [← intCast_def]; funext i
      simp only [φ, intCast_add, intCast_smul_nat, hu₀, hu₁, hu₂, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      push_cast; field_simp [ht_pos.ne']
    have hinj : Set.InjOn φ (tri : Set (Σ _ : ℕ, ℕ)) := fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq ↦ by
      simp only [Finset.mem_coe, tri, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
      have hsub : ∀ {a b}, a < t + 1 → b < t + 1 - a → ((t - a - b : ℕ) : ℝ) = t - a - b :=
        fun _ _ ↦ by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have hzero : (((a₁ : ℝ) - a₂) * D) • (p₁ - p₀) + (((b₁ : ℝ) - b₂) * D) • (p₂ - p₀) = 0 :=
        funext fun i ↦ by
          have hi := congrFun (congrArg intCast heq) i
          simp only [φ, intCast_add, intCast_smul_nat, hu₀, hu₁, hu₂, hsub h₁.1 h₁.2,
            hsub h₂.1 h₂.2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
          linarith
      have hg := Fintype.linearIndependent_iff.mp hli ![((a₁ : ℝ) - a₂) * D, ((b₁ : ℝ) - b₂) * D]
        (by simpa [Fin.sum_univ_two] using hzero)
      have ha : a₁ = a₂ := Nat.cast_injective
        (sub_eq_zero.mp ((mul_eq_zero.mp (by simpa using hg 0)).resolve_right hD_ne))
      have hb : b₁ = b₂ := Nat.cast_injective
        (sub_eq_zero.mp ((mul_eq_zero.mp (by simpa using hg 1)).resolve_right hD_ne))
      subst ha hb; rfl
    rw [← htri, ← Finset.card_image_of_injOn hinj, ehrCount_def, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨ab, hab, rfl⟩; exact hmem ab hab) hfin

/-- Linear Ehrhart growth forbids three affinely independent rational dilation points. -/
theorem not_linearIndependent_of_linear_growth {κ : Type*} {C : Set (κ → ℝ)} (hC : Convex ℝ C)
    (hfin : ∀ s : ℕ, (latticeSet C s).Finite)
    (hlin : ∃ K : ℝ, ∀ s : ℕ, (ehrCount C s : ℝ) ≤ K * ((s : ℝ) + 1))
    {p₀ p₁ p₂ : κ → ℝ} (hp₀ : p₀ ∈ rationalDilationPoints C)
    (hp₁ : p₁ ∈ rationalDilationPoints C) (hp₂ : p₂ ∈ rationalDilationPoints C) :
    ¬ LinearIndependent ℝ ![p₁ - p₀, p₂ - p₀] := fun hli ↦ by
  rcases hlin with ⟨K, hK⟩
  rcases triangle_quadratic_lower_bound hC hp₀ hp₁ hp₂ hli with ⟨D, hD, hquad⟩
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * max K 0 * (D : ℝ))
  have hq := hquad t (hfin (t * D)); have := two_mul_sum_range_sub t
  have hqR : ((t : ℝ) + 1) * ((t : ℝ) + 2) ≤ 2 * (ehrCount C (t * D) : ℝ) := by
    exact_mod_cast (by omega : (t + 1) * (t + 2) ≤ 2 * ehrCount C (t * D))
  have hlin' := (hK (t * D)).trans (mul_le_mul_of_nonneg_right (le_max_left K 0)
    (by positivity : (0 : ℝ) ≤ ((t * D : ℕ) : ℝ) + 1))
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hmul : (((t * D : ℕ) : ℝ) + 1) ≤ (D : ℝ) * ((t : ℝ) + 1) := by push_cast; nlinarith
  have := mul_le_mul_of_nonneg_left hmul (le_max_right K 0)
  have : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  nlinarith

/-- Parametric line characterization: under linear Ehrhart growth, every rational dilation point
lies on the affine line through any two distinct rational dilation points $p_0 \ne p_1$. -/
theorem rationalDilationPoints_eq_line_of_linear_growth {κ : Type*} {C : Set (κ → ℝ)}
    (hC : Convex ℝ C) (hfin : ∀ s : ℕ, (latticeSet C s).Finite)
    (hlin : ∃ K : ℝ, ∀ s : ℕ, (ehrCount C s : ℝ) ≤ K * ((s : ℝ) + 1))
    {p₀ p₁ : κ → ℝ} (hp₀ : p₀ ∈ rationalDilationPoints C)
    (hp₁ : p₁ ∈ rationalDilationPoints C) (hne : p₀ ≠ p₁)
    {p : κ → ℝ} (hp : p ∈ rationalDilationPoints C) : ∃ t : ℝ, p = p₀ + t • (p₁ - p₀) := by
  have hdep := not_linearIndependent_of_linear_growth hC hfin hlin hp₀ hp₁ hp
  rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
  rcases hdep with ⟨g, hgsum, i, hgi⟩
  rw [Fin.sum_univ_two] at hgsum; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hgsum
  by_cases hg1 : g 1 = 0
  · have hg0 : g 0 ≠ 0 := by fin_cases i <;> [exact hgi; exact (hgi hg1).elim]
    rw [hg1, zero_smul, add_zero, smul_eq_zero] at hgsum
    exact (hne (sub_eq_zero.mp (hgsum.resolve_left hg0)).symm).elim
  · have h1 : g 1 • (p - p₀) = (-g 0) • (p₁ - p₀) := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hgsum
    have h2 := congrArg ((g 1)⁻¹ • ·) h1
    simp only [smul_smul, inv_mul_cancel₀ hg1, one_smul, ← div_eq_inv_mul] at h2
    exact ⟨-(g 0) / g 1, by rw [← h2, add_sub_cancel]⟩

/-- Under linear Ehrhart growth, the rational dilation points of any convex set are collinear. -/
theorem collinear_rationalDilationPoints_of_linear_growth {κ : Type*} {C : Set (κ → ℝ)}
    (hC : Convex ℝ C) (hfin : ∀ s : ℕ, (latticeSet C s).Finite)
    (hlin : ∃ K : ℝ, ∀ s : ℕ, (ehrCount C s : ℝ) ≤ K * ((s : ℝ) + 1)) :
    Collinear ℝ (rationalDilationPoints C) := by
  by_cases hsub : (rationalDilationPoints C).Subsingleton
  · rcases hsub.eq_empty_or_singleton with h | ⟨p, h⟩
    · exact h ▸ collinear_empty ℝ _
    · exact h ▸ collinear_singleton ℝ p
  · rcases Set.not_subsingleton_iff.mp hsub with ⟨p₀, hp₀, p₁, hp₁, hne⟩
    refine (collinear_iff_of_mem hp₀).mpr ⟨p₁ - p₀, fun p hp ↦ ?_⟩
    rcases rationalDilationPoints_eq_line_of_linear_growth hC hfin hlin hp₀ hp₁ hne hp with ⟨t, rfl⟩
    exact ⟨t, by rw [vadd_eq_add, add_comm]⟩

end RationalDilations

/-! ### Primitive integer vectors and lattice line reduction -/

section LatticeLineReduction

/-- Any nonzero $v \in \mathbb{Z}^\kappa$ ($\kappa$ finite) is a positive multiple of a nonzero
primitive integer vector $w \in \mathbb{Z}^\kappa$: every integer vector on $\mathbb{R} w$ is an
integer multiple of $w$. -/
theorem exists_primitive_direction {κ : Type*} [Finite κ] {v : κ → ℤ} (hv : v ≠ 0) :
    ∃ (g : ℕ) (w : κ → ℤ), 0 < g ∧ w ≠ 0 ∧ v = (g : ℤ) • w ∧
      ∀ (r : ℝ) (z : κ → ℤ), intCast z = r • intCast w → ∃ k : ℤ, (k : ℝ) = r ∧ z = k • w := by
  classical
  have := Fintype.ofFinite κ
  let g : ℕ := Finset.univ.gcd fun i : κ ↦ (v i).natAbs
  rcases exists_coord_ne_zero hv with ⟨i₀, hi₀⟩
  have hg_dvd : ∀ i : κ, g ∣ (v i).natAbs := fun i ↦ Finset.gcd_dvd (Finset.mem_univ i)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ hi₀ (by
    have h0 := hg_dvd i₀; rwa [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at h0)
  let w : κ → ℤ := fun i ↦ v i / (g : ℤ)
  have hgw : v = (g : ℤ) • w := funext fun i ↦
    (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (hg_dvd i))).symm
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv (by rwa [hw0, smul_zero] at hgw)
  have hgcd_w : Finset.univ.gcd (fun i : κ ↦ (w i).natAbs) = 1 := by
    have hmul : g * Finset.univ.gcd (fun i : κ ↦ (w i).natAbs) ∣ g := Finset.dvd_gcd fun i _ ↦ by
      have h1 : v i = (g : ℤ) * w i := by
        simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hgw i
      rw [h1, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_dvd_mul_left g (Finset.gcd_dvd (Finset.mem_univ i))
    exact Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_left hg_pos).mp (by simpa using hmul))
  refine ⟨g, w, hg_pos, hw_ne, hgw, fun r z hz ↦ ?_⟩
  rcases exists_coord_ne_zero hw_ne with ⟨i₁, hi₁⟩
  let q : ℚ := (z i₁ : ℚ) / (w i₁ : ℚ)
  have hqr : (q : ℝ) = r := by
    have hz1 : (z i₁ : ℝ) = r * w i₁ := by
      simpa only [intCast_apply, Pi.smul_apply, smul_eq_mul] using congrFun hz i₁
    dsimp only [q]; push_cast; rw [hz1, mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr hi₁)]
  have hden1 : q.den = 1 := by
    refine Nat.eq_one_of_dvd_one (hgcd_w ▸ Finset.dvd_gcd fun i _ ↦ ?_)
    have hziR : ((z i : ℚ) : ℝ) = ((q * (w i : ℚ) : ℚ) : ℝ) := by
      have hi := congrFun hz i; simp only [intCast_apply, Pi.smul_apply, smul_eq_mul] at hi
      push_cast; rw [hqr, hi]
    have hmulZ : (q.den : ℤ) * z i = q.num * w i := by
      have h1 := congrArg ((q.den : ℚ) * ·) (Rat.cast_injective hziR)
      rw [← mul_assoc, (congrArg ((q.den : ℚ) * ·) (Rat.num_div_den q).symm).trans
        (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz))] at h1
      exact_mod_cast h1
    have hnat : q.den * (z i).natAbs = q.num.natAbs * (w i).natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hmulZ
    exact q.reduced.symm.dvd_of_dvd_mul_left ⟨(z i).natAbs, hnat.symm⟩
  have hq_int : (q.num : ℚ) = q := by
    have := Rat.num_div_den q; rw [hden1, Nat.cast_one, div_one] at this; exact this
  have hqr_int : (q.num : ℝ) = r :=
    (Rat.cast_intCast _).symm.trans ((congrArg Rat.cast hq_int).trans hqr)
  exact ⟨q.num, hqr_int, intCast_injective (by rw [hz, intCast_zsmul, hqr_int])⟩

/-- **Primitive lattice line reduction**: if $C \subseteq \mathbb{R}^\kappa$ ($\kappa$ finite) is
convex with collinear rational dilation points containing $p_0 \ne p_1$, there exist a minimal
positive period $d \ge 1$, integer vectors $u_0, w_0 \in \mathbb{Z}^\kappa$ ($w_0 \ne 0$), and a
convex set $I \subseteq \mathbb{R}$ containing a closed interval $[x_0, x_1]$ ($x_0 < x_1$) such
that $L_s(C) = \emptyset$ for $s > 0$ with $d \nmid s$, and for all $k > 0$,
$z \in L_{kd}(C) \iff \exists t \in \mathbb{Z},\ z = k u_0 + t w_0 \land t \in (kd) I$. -/
theorem collinear_lattice_line_reduction {κ : Type*} [Finite κ] {C : Set (κ → ℝ)}
    (hC : Convex ℝ C) (hcol : Collinear ℝ (rationalDilationPoints C))
    {p₀ p₁ : κ → ℝ} (hp₀ : p₀ ∈ rationalDilationPoints C)
    (hp₁ : p₁ ∈ rationalDilationPoints C) (hne : p₀ ≠ p₁) :
    ∃ (d : ℕ) (u₀ w₀ : κ → ℤ) (I : Set ℝ),
      0 < d ∧ w₀ ≠ 0 ∧ Convex ℝ I ∧ (∃ x₀ x₁ : ℝ, x₀ < x₁ ∧ Set.Icc x₀ x₁ ⊆ I) ∧
      (∀ s : ℕ, 0 < s → ¬ d ∣ s → latticeSet C s = ∅) ∧
      (∀ k : ℕ, 0 < k → ∀ z : κ → ℤ, z ∈ latticeSet C (k * d) ↔
        ∃ t : ℤ, z = (k : ℤ) • u₀ + t • w₀ ∧ (t : ℝ) ∈ ((k * d : ℕ) : ℝ) • I) := by
  classical
  have hcol_param : ∀ p ∈ rationalDilationPoints C, ∃ r : ℝ, p = p₀ + r • (p₁ - p₀) := by
    rcases (collinear_iff_of_mem hp₀).mp hcol with ⟨v, hv⟩; rcases hv p₁ hp₁ with ⟨r₁, hr₁⟩
    have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ hne (by simpa only [h0, zero_smul, zero_vadd] using hr₁.symm)
    intro p hp; rcases hv p hp with ⟨r, rfl⟩
    exact ⟨r * r₁⁻¹, by
      rw [show p₁ - p₀ = r₁ • v by rw [hr₁, vadd_eq_add, add_sub_cancel_right], smul_smul,
        mul_assoc, inv_mul_cancel₀ hr₁_ne, mul_one, vadd_eq_add, add_comm]⟩
  rcases mem_rationalDilationPoints_iff_mem_and_smul.mp hp₀ with ⟨hp₀C, s₀, hs₀, z₀, hz₀⟩
  rcases mem_rationalDilationPoints_iff_mem_and_smul.mp hp₁ with ⟨hp₁C, s₁, hs₁, z₁, hz₁⟩
  let v₀ : κ → ℤ := (s₀ : ℤ) • z₁ - (s₁ : ℤ) • z₀
  have hv₀_cast : intCast v₀ = ((s₀ : ℝ) * s₁) • (p₁ - p₀) := by
    simp only [v₀, intCast_sub, intCast_zsmul, Int.cast_natCast, ← hz₀, ← hz₁, smul_smul,
      smul_sub, mul_comm (s₁ : ℝ) s₀]
  have hs₀₁_pos : (0 : ℝ) < (s₀ : ℝ) * s₁ := by positivity
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp ((smul_eq_zero.mp
    (by rw [← hv₀_cast, h0, intCast_zero])).resolve_left hs₀₁_pos.ne')).symm
  rcases exists_primitive_direction hv₀_ne with ⟨g, w₀, hg_pos, hw₀_ne, hgw, hprim⟩
  let c : ℝ := (g : ℝ) / ((s₀ : ℝ) * s₁)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hg_pos) hs₀₁_pos
  have hp_diff : p₁ - p₀ = c • intCast w₀ := funext fun i ↦ by
    have hi := congrFun (show (g : ℝ) • intCast w₀ = ((s₀ : ℝ) * s₁) • (p₁ - p₀) by
      rw [← hv₀_cast, hgw, intCast_zsmul, Int.cast_natCast]) i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    dsimp only [c]; field_simp [hs₀₁_pos.ne']; linarith
  let inLine (z : κ → ℤ) (s : ℕ) : Prop := ∃ r : ℝ, intCast z = (s : ℝ) • p₀ + r • intCast w₀
  have hex : ∃ s : ℕ, 0 < s ∧ ∃ u : κ → ℤ, inLine u s :=
    ⟨s₀, hs₀, z₀, 0, by rw [zero_smul, add_zero, hz₀]⟩
  let d : ℕ := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  rcases (Nat.find_spec hex).2 with ⟨u₀, t₀, hu₀⟩
  have hsub_line : ∀ {s k : ℕ} {z : κ → ℤ} {r : ℝ}, intCast z = (s : ℝ) • p₀ + r • intCast w₀ →
      intCast (z - (k : ℤ) • u₀) = ((s : ℝ) - k * d) • p₀ + (r - k * t₀) • intCast w₀ := fun hzr ↦
    funext fun i ↦ by
      have h1 := congrFun hzr i; have h2 := congrFun hu₀ i
      simp only [intCast_sub, intCast_zsmul, Int.cast_natCast, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2]; ring
  have hin_mem : ∀ {s : ℕ} {z : κ → ℤ}, 0 < s → z ∈ latticeSet C s → inLine z s :=
    fun {s z} hs hz ↦ by
      rcases hcol_param _ ⟨s, hs, z, hz, rfl⟩ with ⟨r, hr⟩
      have h := congrArg ((s : ℝ) • ·) hr
      simp only [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hs.ne'), one_smul,
        smul_add, hp_diff] at h
      exact ⟨(s : ℝ) * r * c, by rw [h]; congr 2; ring⟩
  have hd_dvd : ∀ {s : ℕ} {z : κ → ℤ}, inLine z s → d ∣ s := fun {s z} ⟨r, hzr⟩ ↦ by
    by_cases hrem : s % d = 0
    · exact Nat.dvd_of_mod_eq_zero hrem
    · exfalso
      have hs_eq : ((s % d : ℕ) : ℝ) = (s : ℝ) - (s / d : ℕ) * d := by
        have : (s : ℝ) = (s / d : ℕ) * d + (s % d : ℕ) := by
          have := Nat.div_add_mod s d; exact_mod_cast (by linarith : s = s / d * d + s % d)
        linarith
      exact Nat.find_min hex (Nat.mod_lt s hd_pos) ⟨Nat.pos_of_ne_zero hrem,
        z - ((s / d : ℕ) : ℤ) • u₀, r - (s / d : ℕ) * t₀, by rw [hs_eq]; exact hsub_line hzr⟩
  let q₀ : κ → ℝ := ((d : ℝ)⁻¹) • intCast u₀
  have hq₀_eq : q₀ = p₀ + (t₀ / d) • intCast w₀ := funext fun i ↦ by
    have hi := congrFun hu₀ i; simp only [q₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi]; field_simp [hd_posR.ne']; ring
  let I : Set ℝ := {x : ℝ | q₀ + x • intCast w₀ ∈ C}
  have hI_conv : Convex ℝ I := fun x hx y hy a b ha hb hab ↦ by
    change q₀ + (a * x + b * y) • intCast w₀ ∈ C; convert hC hx hy ha hb hab using 1
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hab.symm * q₀ i
  have hx₀ : -(t₀ / d) ∈ I := by
    change q₀ + (-(t₀ / d)) • intCast w₀ ∈ C
    rwa [hq₀_eq, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  have hx₁ : -(t₀ / d) + c ∈ I := by
    change q₀ + (-(t₀ / d) + c) • intCast w₀ ∈ C
    rwa [hq₀_eq, add_assoc, ← add_smul, add_neg_cancel_left, ← hp_diff, add_sub_cancel]
  refine ⟨d, u₀, w₀, I, hd_pos, hw₀_ne, hI_conv,
    ⟨-(t₀ / d), -(t₀ / d) + c, by linarith, hI_conv.ordConnected.out hx₀ hx₁⟩,
    fun s hs hndvd ↦ Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hndvd (hd_dvd (hin_mem hs hz)),
    fun k hk z ↦ ?_⟩
  have hkd_pos : 0 < k * d := Nat.mul_pos hk hd_pos
  refine ⟨fun hz ↦ ?_, fun ⟨t, hzt, x, hxI, htx⟩ ↦ ?_⟩
  · rcases hin_mem hkd_pos hz with ⟨r, hzr⟩
    have hdiff : intCast (z - (k : ℤ) • u₀) = (r - (k : ℝ) * t₀) • intCast w₀ := by
      have h := hsub_line (k := k) hzr; push_cast at h
      simpa only [sub_self, zero_smul, zero_add] using h
    rcases hprim _ _ hdiff with ⟨t, _, ht⟩
    have hzeq : z = (k : ℤ) • u₀ + t • w₀ := by rw [← ht, add_sub_cancel]
    refine ⟨t, hzeq, (t : ℝ) / ((k * d : ℕ) : ℝ), ?_, by
      simp only [smul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℝ).mpr hkd_pos.ne')]⟩
    change q₀ + ((t : ℝ) / ((k * d : ℕ) : ℝ)) • intCast w₀ ∈ C
    convert (mem_latticeSet_iff_inv_smul_mem hkd_pos).mp hz using 1
    funext i; simp only [hzeq, q₀, intCast_add, intCast_zsmul, Int.cast_natCast, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast; field_simp [Nat.cast_ne_zero.mpr hk.ne', hd_posR.ne']
  · subst hzt; simp only [smul_eq_mul] at htx
    refine mem_latticeSet.mpr (Set.mem_smul_set.mpr ⟨q₀ + x • intCast w₀, hxI, ?_⟩)
    rw [← intCast_def]; funext i; simp only [q₀, intCast_add, intCast_zsmul, Int.cast_natCast,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, ← mul_assoc, ← mul_assoc, htx]; congr 1; push_cast; field_simp [hd_posR.ne']

/-- Transfers `ehrCount` and finiteness across an affine lattice correspondence with $w_0 \ne 0$. -/
theorem ehrCount_eq_ncard_of_line_correspondence {κ : Type*} {C : Set (κ → ℝ)} {s : ℕ}
    {u w₀ : κ → ℤ} (hw₀ : w₀ ≠ 0) {I : Set ℝ}
    (hcorr : ∀ z : κ → ℤ, z ∈ latticeSet C s ↔
      ∃ t : ℤ, z = u + t • w₀ ∧ (t : ℝ) ∈ (s : ℝ) • I) :
    ehrCount C s = Set.ncard {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I} ∧
      ((latticeSet C s).Finite ↔ {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I}.Finite) := by
  let g : ℤ → (κ → ℤ) := fun t ↦ u + t • w₀
  have hg_inj : Function.Injective g := fun _ _ h ↦ by
    rcases exists_coord_ne_zero hw₀ with ⟨i, hi⟩
    exact mul_right_cancel₀ hi
      (by simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (add_left_cancel h) i)
  have himg : latticeSet C s = g '' {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I} := Set.ext fun z ↦ by
    rw [hcorr z, Set.mem_image]
    exact ⟨fun ⟨t, h, ht⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, h.symm, ht⟩⟩
  rw [ehrCount_def, himg, Set.ncard_image_of_injective _ hg_inj,
    Set.finite_image_iff hg_inj.injOn]
  exact ⟨rfl, Iff.rfl⟩

/-- Lower bound on integer points in a positive dilation of $I \supseteq [x_0, x_1]$. -/
theorem int_dilation_ncard_lower_bound_of_Icc {I : Set ℝ} {x₀ x₁ : ℝ} (hIcc : Set.Icc x₀ x₁ ⊆ I)
    {s : ℕ} (hs : 0 < s) (hfin : {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I}.Finite) :
    (s : ℝ) * (x₁ - x₀) - 1 ≤ (Set.ncard {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I} : ℝ) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  refine linear_lb_of_Icc_sub (a := ⌈(s : ℝ) * x₀⌉) (b := ⌊(s : ℝ) * x₁⌋)
    (by linarith [Int.ceil_lt_add_one ((s : ℝ) * x₀), Int.sub_one_lt_floor ((s : ℝ) * x₁)])
    (fun _ t ht ↦ ?_) hfin
  rw [Finset.mem_coe, Finset.mem_Icc] at ht
  have h1 : (s : ℝ) * x₀ ≤ t := (Int.le_ceil _).trans (by exact_mod_cast ht.1)
  have h2 : (t : ℝ) ≤ (s : ℝ) * x₁ :=
    (by exact_mod_cast ht.2 : (t : ℝ) ≤ ⌊(s : ℝ) * x₁⌋).trans (Int.floor_le _)
  exact ⟨(t : ℝ) / s, hIcc ⟨(le_div_iff₀ hs_pos).mpr (by linarith),
    (div_le_iff₀ hs_pos).mpr (by linarith)⟩, by simp [mul_div_cancel₀ _ hs_pos.ne']⟩

end LatticeLineReduction

/-! ### One-dimensional convex sets disjoint from $\mathbb{Z}$ -/

section OneDimConvex

/-- Every nonempty convex subset of $\mathbb{R}$ disjoint from $\mathbb{Z}$ lies in $(n, n+1)$. -/
theorem convex_disjoint_int_subset_Ioo {I : Set ℝ} (hI : Convex ℝ I)
    (hdisj : ∀ z : ℤ, (z : ℝ) ∉ I) (hne : I.Nonempty) :
    ∃ n : ℤ, I ⊆ Set.Ioo (n : ℝ) ((n + 1 : ℤ) : ℝ) := by
  rcases hne with ⟨x, hx⟩
  refine ⟨⌊x⌋, fun y hy ↦ ⟨?_, ?_⟩⟩
  · by_contra h; push Not at h; exact hdisj ⌊x⌋ (hI.ordConnected.out hy hx ⟨h, Int.floor_le x⟩)
  · by_contra h; push Not at h
    exact hdisj (⌊x⌋ + 1) (hI.ordConnected.out hx hy
      ⟨(by push_cast; exact Int.lt_floor_add_one x : x < ((⌊x⌋ + 1 : ℤ) : ℝ)).le, h⟩)

/-- Integer translation invariance for the 1D integer dilation count and finiteness. -/
theorem ncard_int_mem_smul_translate (I : Set ℝ) (n : ℤ) (s : ℕ) :
    Set.ncard {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I} =
      Set.ncard {t : ℤ | (t : ℝ) ∈ (s : ℝ) • {x : ℝ | x + (n : ℝ) ∈ I}} ∧
    ({t : ℤ | (t : ℝ) ∈ (s : ℝ) • I}.Finite ↔
      {t : ℤ | (t : ℝ) ∈ (s : ℝ) • {x : ℝ | x + (n : ℝ) ∈ I}}.Finite) := by
  let g : ℤ → ℤ := fun t ↦ t + (s : ℤ) * n
  have hg_inj : Function.Injective g := fun _ _ h ↦ by dsimp only [g] at h; omega
  have himg : {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I} =
      g '' {t : ℤ | (t : ℝ) ∈ (s : ℝ) • {x : ℝ | x + (n : ℝ) ∈ I}} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_smul_set, smul_eq_mul, g]
    exact ⟨fun ⟨y, hy, hsy⟩ ↦ ⟨t - (s : ℤ) * n,
        ⟨y - n, by simpa only [Set.mem_ofPred_eq, sub_add_cancel] using hy,
          by push_cast; linarith⟩, by omega⟩,
      fun ⟨_, ⟨x, hx, hsx⟩, ht⟩ ↦ ⟨x + n, hx, by subst ht; push_cast; linarith⟩⟩
  rw [himg, Set.ncard_image_of_injective _ hg_inj, Set.finite_image_iff hg_inj.injOn]
  exact ⟨rfl, Iff.rfl⟩

/-- Every dilation of $I \subseteq (0, 1)$ contains finitely many integers. -/
theorem finite_int_mem_smul_of_subset_Ioo {I : Set ℝ} (hsub : I ⊆ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I}.Finite :=
  (Set.finite_Icc (0 : ℤ) (s : ℤ)).subset fun t ⟨x, hx, htx⟩ ↦ by
    simp only [smul_eq_mul] at htx; rcases hsub hx with ⟨hx0, hx1⟩
    exact ⟨by exact_mod_cast (htx ▸ mul_nonneg (Nat.cast_nonneg s) hx0.le : (0 : ℝ) ≤ t),
      by exact_mod_cast (htx ▸ (mul_le_mul_of_nonneg_left hx1.le (Nat.cast_nonneg s)).trans_eq
        (mul_one _) : (t : ℝ) ≤ s)⟩

private lemma shift_subset_Ioo {I : Set ℝ} {n : ℤ} (hn : I ⊆ Set.Ioo (n : ℝ) ((n + 1 : ℤ) : ℝ)) :
    {x : ℝ | x + (n : ℝ) ∈ I} ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦ by
  rcases hn hx with ⟨h1, h2⟩; push_cast at h2; exact ⟨by linarith, by linarith⟩

/-- Every dilation of a convex subset of $\mathbb{R}$ disjoint from $\mathbb{Z}$ is finite. -/
theorem finite_int_mem_smul_of_convex_disjoint_int {I : Set ℝ} (hI : Convex ℝ I)
    (hdisj : ∀ z : ℤ, (z : ℝ) ∉ I) (s : ℕ) : {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I}.Finite := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp only [Set.smul_set_empty, Set.mem_empty_iff_false, Set.ofPred_false, Set.finite_empty]
  · rcases convex_disjoint_int_subset_Ioo hI hdisj hne with ⟨n, hn⟩
    rw [(ncard_int_mem_smul_translate I n s).2]
    exact finite_int_mem_smul_of_subset_Ioo (shift_subset_Ioo hn) s

/-- Sharp linear asymptotic for any nonempty bounded convex $I \subseteq \mathbb{R}$: for all
$s \ge 1$, $\bigl||sI \cap \mathbb{Z}| - (\sup I - \inf I) s\bigr| \le 1$. -/
theorem abs_ncard_int_mem_smul_sub_length_le_one {I : Set ℝ} (hI : Convex ℝ I)
    (hne : I.Nonempty) (hbddL : BddBelow I) (hbddU : BddAbove I) {s : ℕ} (hs : 1 ≤ s) :
    |(Set.ncard {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I} : ℝ) - (sSup I - sInf I) * (s : ℝ)| ≤ 1 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  let a := sInf I; let b := sSup I
  have hab : a ≤ b := by
    rcases hne with ⟨x₀, hx₀⟩; exact (csInf_le hbddL hx₀).trans (le_csSup hbddU hx₀)
  have hsub_u : {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I} ⊆
      (Finset.Icc ⌈(s : ℝ) * a⌉ ⌊(s : ℝ) * b⌋ : Set ℤ) := fun t ⟨x, hx, htx⟩ ↦ by
    simp only [smul_eq_mul] at htx; rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (htx ▸ mul_le_mul_of_nonneg_left (csInf_le hbddL hx) hs_pos.le),
      Int.le_floor.mpr (htx ▸ mul_le_mul_of_nonneg_left (le_csSup hbddU hx) hs_pos.le)⟩
  have hfin := (Finset.finite_toSet _).subset hsub_u
  have hupper : (Set.ncard {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I} : ℝ) ≤ (b - a) * s + 1 := by
    have hleR : (Set.ncard {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I} : ℝ) ≤
        ((Finset.Icc ⌈(s : ℝ) * a⌉ ⌊(s : ℝ) * b⌋).card : ℝ) := by
      exact_mod_cast (by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub_u (Finset.finite_toSet _))
    by_cases hord : ⌈(s : ℝ) * a⌉ ≤ ⌊(s : ℝ) * b⌋
    · rw [card_int_Icc_cast hord] at hleR
      linarith [Int.le_ceil ((s : ℝ) * a), Int.floor_le ((s : ℝ) * b)]
    · rw [Finset.Icc_eq_empty hord, Finset.card_empty, Nat.cast_zero] at hleR
      linarith [mul_nonneg (sub_nonneg.mpr hab) hs_pos.le]
  have hlower : (b - a) * s - 1 ≤ (Set.ncard {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I} : ℝ) :=
    linear_lb_of_Icc_sub (a := ⌊(s : ℝ) * a⌋ + 1) (b := ⌈(s : ℝ) * b⌉ - 1)
      (by push_cast; linarith [Int.floor_le ((s : ℝ) * a), Int.le_ceil ((s : ℝ) * b)])
      (fun _ t ht ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at ht
        have hgt : (s : ℝ) * a < t := by
          have : (⌊(s : ℝ) * a⌋ : ℝ) + 1 ≤ t := by exact_mod_cast ht.1
          linarith [Int.lt_floor_add_one ((s : ℝ) * a)]
        have hlt : (t : ℝ) < (s : ℝ) * b := by
          have : (t : ℝ) ≤ (⌈(s : ℝ) * b⌉ : ℝ) - 1 := by exact_mod_cast ht.2
          linarith [Int.ceil_lt_add_one ((s : ℝ) * b)]
        rcases (csInf_lt_iff hbddL hne).mp
          ((lt_div_iff₀ hs_pos).mpr (by rw [mul_comm]; exact hgt)) with ⟨x₁, hx₁, hx₁_lt⟩
        rcases (lt_csSup_iff hbddU hne).mp
          ((div_lt_iff₀ hs_pos).mpr (by rw [mul_comm]; exact hlt)) with ⟨x₂, hx₂, hx₂_gt⟩
        exact ⟨(t : ℝ) / s, hI.ordConnected.out hx₁ hx₂ ⟨hx₁_lt.le, hx₂_gt.le⟩,
          by simp [mul_div_cancel₀ _ hs_pos.ne']⟩) hfin
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For convex $I \subseteq (0, 1)$ and $s \ge 1$, the newly appearing integers
$((s + 1) I \cap \mathbb{Z}) \setminus (s I \cap \mathbb{Z})$ form a subsingleton. -/
theorem subsingleton_sdiff_int_mem_smul_succ {I : Set ℝ} (hI : Convex ℝ I)
    (hsub : I ⊆ Set.Ioo (0 : ℝ) 1) {s : ℕ} (hs : 1 ≤ s) :
    ({t : ℤ | (t : ℝ) ∈ ((s + 1 : ℕ) : ℝ) • I} \
      {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I}).Subsingleton := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hlt_contra : ∀ {t₁ t₂ : ℤ},
      t₁ ∈ {t : ℤ | (t : ℝ) ∈ ((s + 1 : ℕ) : ℝ) • I} \ {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I} →
      t₂ ∈ {t : ℤ | (t : ℝ) ∈ ((s + 1 : ℕ) : ℝ) • I} \ {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I} →
      t₁ < t₂ → False := by
    rintro t₁ t₂ ⟨⟨x₁, hx₁, htx₁⟩, ht₁_out⟩ ⟨⟨x₂, hx₂, htx₂⟩, _⟩ hlt
    simp only [smul_eq_mul] at htx₁ htx₂
    have : (0 : ℝ) < t₁ := by rw [← htx₁]; exact mul_pos hs1_pos (hsub hx₁).1
    have : t₂ < (s : ℤ) + 1 := by
      exact_mod_cast (by have := (mul_lt_mul_of_pos_left (hsub hx₂).2 hs1_pos).trans_eq (mul_one _)
                         rw [htx₂] at this; push_cast at this; exact this : (t₂ : ℝ) < s + 1)
    have : (t₁ : ℝ) + 1 ≤ t₂ := by exact_mod_cast (by omega : t₁ + 1 ≤ t₂)
    have : (t₁ : ℝ) ≤ s := by exact_mod_cast (by omega : t₁ ≤ (s : ℤ))
    have hy1 : x₁ ≤ (t₁ : ℝ) / s := by
      rw [← mul_div_cancel_left₀ x₁ hs1_pos.ne', htx₁, div_le_div_iff₀ hs1_pos hs_pos]
      push_cast; nlinarith
    have hy2 : (t₁ : ℝ) / s ≤ x₂ := by
      rw [← mul_div_cancel_left₀ x₂ hs1_pos.ne', htx₂, div_le_div_iff₀ hs_pos hs1_pos]
      push_cast; nlinarith
    exact ht₁_out ⟨(t₁ : ℝ) / s, hI.ordConnected.out hx₁ hx₂ ⟨hy1, hy2⟩,
      by simp [mul_div_cancel₀ _ hs_pos.ne']⟩
  intro t₁ ht₁ t₂ ht₂
  rcases lt_trichotomy t₁ t₂ with h | rfl | h
  · exact (hlt_contra ht₁ ht₂ h).elim
  · rfl
  · exact (hlt_contra ht₂ ht₁ h).elim

/-- For any convex $I \subseteq (0, 1)$ and $s \in \mathbb{N}$,
$|(s + 1)I \cap \mathbb{Z}| \le |sI \cap \mathbb{Z}| + 1$. -/
theorem ncard_int_mem_smul_succ_le_of_subset_Ioo {I : Set ℝ} (hI : Convex ℝ I)
    (hsub : I ⊆ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    Set.ncard {t : ℤ | (t : ℝ) ∈ ((s + 1 : ℕ) : ℝ) • I} ≤
      Set.ncard {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I} + 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [show {t : ℤ | (t : ℝ) ∈ ((0 + 1 : ℕ) : ℝ) • I} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun t ⟨x, hx, htx⟩ ↦ by
        simp only [zero_add, Nat.cast_one, smul_eq_mul, one_mul] at htx
        rcases hsub hx with ⟨h0, h1⟩; rw [htx] at h0 h1
        have : (0 : ℤ) < t := by exact_mod_cast h0
        have : t < (1 : ℤ) := by exact_mod_cast h1
        omega, Set.ncard_empty]
    exact Nat.zero_le _
  · let A : Set ℤ := {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I}
    let B : Set ℤ := {t : ℤ | (t : ℝ) ∈ ((s + 1 : ℕ) : ℝ) • I}
    exact (Set.ncard_le_ncard (fun t ht ↦ by
      by_cases h : t ∈ A <;> [exact Or.inl h; exact Or.inr ⟨ht, h⟩])
      ((finite_int_mem_smul_of_subset_Ioo hsub s).union
        ((finite_int_mem_smul_of_subset_Ioo hsub (s + 1)).sdiff (t := A)))).trans
      ((Set.ncard_union_le A (B \ A)).trans (Nat.add_le_add_left
        (ncard_le_one_of_subsingleton (subsingleton_sdiff_int_mem_smul_succ hI hsub hs)) _))

/-- **One-step jump bound for 1D convex sets disjoint from $\mathbb{Z}$**: for every convex
$I \subseteq \mathbb{R}$ disjoint from $\mathbb{Z}$ and every $s \in \mathbb{N}$,
$|(s + 1)I \cap \mathbb{Z}| \le |sI \cap \mathbb{Z}| + 1$. -/
theorem ncard_int_mem_smul_succ_le_of_convex_disjoint_int {I : Set ℝ} (hI : Convex ℝ I)
    (hdisj : ∀ z : ℤ, (z : ℝ) ∉ I) (s : ℕ) :
    Set.ncard {t : ℤ | (t : ℝ) ∈ ((s + 1 : ℕ) : ℝ) • I} ≤
      Set.ncard {t : ℤ | (t : ℝ) ∈ (s : ℝ) • I} + 1 := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp only [Set.smul_set_empty, Set.mem_empty_iff_false, Set.ofPred_false, Set.ncard_empty]
    omega
  · rcases convex_disjoint_int_subset_Ioo hI hdisj hne with ⟨n, hn⟩
    rw [(ncard_int_mem_smul_translate I n (s + 1)).1, (ncard_int_mem_smul_translate I n s).1]
    have hI'_conv : Convex ℝ {x : ℝ | x + (n : ℝ) ∈ I} := fun x hx y hy a b ha hb hab ↦ by
      change a * x + b * y + n ∈ I
      convert hI hx hy ha hb hab using 1; linear_combination hab.symm * n
    exact ncard_int_mem_smul_succ_le_of_subset_Ioo hI'_conv (shift_subset_Ioo hn) s

end OneDimConvex

/-! ### Master linear-growth dichotomy and positive-combination obstruction -/

section MasterObstruction

/-- **Linear-growth convex scaling dichotomy**: a convex $C \subseteq \mathbb{R}^\kappa$ ($\kappa$
finite) with finite lattice sets, $L_1(C) = \emptyset$, and linear Ehrhart growth satisfies either
$\mathrm{ehr}_C(s + 1) \le \mathrm{ehr}_C(s) + 1$ for all $s \in \mathbb{N}$, or has a period
$d \ge 2$ and slope $\ell > 0$ with $\mathrm{ehr}_C(s) = 0$ when $s > 0$, $d \nmid s$, and
$\mathrm{ehr}_C(kd) \ge (kd)\ell - 1$ for all $k > 0$. -/
theorem convex_ehrCount_linear_growth_dichotomy {κ : Type*} [Finite κ] {C : Set (κ → ℝ)}
    (hC : Convex ℝ C) (hfin : ∀ s : ℕ, (latticeSet C s).Finite) (h1 : latticeSet C 1 = ∅)
    (hlin : ∃ K : ℝ, ∀ s : ℕ, (ehrCount C s : ℝ) ≤ K * ((s : ℝ) + 1)) :
    (∀ s : ℕ, ehrCount C (s + 1) ≤ ehrCount C s + 1) ∨
      ∃ (d : ℕ) (ℓ : ℝ), 2 ≤ d ∧ 0 < ℓ ∧
        (∀ s : ℕ, 0 < s → ¬ d ∣ s → ehrCount C s = 0) ∧
        (∀ k : ℕ, 0 < k → ((k * d : ℕ) : ℝ) * ℓ - 1 ≤ (ehrCount C (k * d) : ℝ)) := by
  by_cases hsub : (rationalDilationPoints C).Subsingleton
  · exact Or.inl fun s ↦ (ehrCount_le_one_of_subsingleton_rationalDilationPoints hsub
      (s + 1)).trans (Nat.le_add_left 1 _)
  · rcases Set.not_subsingleton_iff.mp hsub with ⟨p₀, hp₀, p₁, hp₁, hne⟩
    rcases collinear_lattice_line_reduction hC
      (collinear_rationalDilationPoints_of_linear_growth hC hfin hlin) hp₀ hp₁ hne with
      ⟨d, u₀, w₀, I, hd_pos, hw₀_ne, hI_conv, ⟨x₀, x₁, hx_lt, hIcc⟩, hvan, hcorr⟩
    by_cases hd1 : d = 1
    · left; subst hd1
      have hdisj : ∀ t : ℤ, (t : ℝ) ∉ I := fun t ht ↦ by
        have hm := (hcorr 1 Nat.one_pos ((1 : ℤ) • u₀ + t • w₀)).mpr
          ⟨t, rfl, by simpa only [Nat.mul_one, Nat.cast_one, one_smul]⟩
        simp only [Nat.mul_one, h1, Set.mem_empty_iff_false] at hm
      intro s; rcases Nat.eq_zero_or_pos s with rfl | hs
      · rw [zero_add, ehrCount_def, h1, Set.ncard_empty]; exact Nat.zero_le _
      · have e1 := (ehrCount_eq_ncard_of_line_correspondence hw₀_ne (hcorr s hs)).1
        have e2 := (ehrCount_eq_ncard_of_line_correspondence hw₀_ne (hcorr _ (Nat.succ_pos s))).1
        simp only [Nat.mul_one] at e1 e2; rw [e1, e2]
        exact ncard_int_mem_smul_succ_le_of_convex_disjoint_int hI_conv hdisj s
    · right
      refine ⟨d, x₁ - x₀, by omega, sub_pos.mpr hx_lt,
        fun s hs hn ↦ by rw [ehrCount_def, hvan s hs hn, Set.ncard_empty], fun k hk ↦ ?_⟩
      have he := ehrCount_eq_ncard_of_line_correspondence hw₀_ne (hcorr k hk)
      rw [he.1]; exact int_dilation_ncard_lower_bound_of_Icc hIcc (Nat.mul_pos hk hd_pos)
        (he.2.mp (hfin (k * d)))

private lemma periodic_components_empty {ι : Type*} {κ : ι → Type*}
    {C : ∀ j, Set (κ j → ℝ)} {c : ι → ℝ} {f : ℕ → ℝ} {L M : ℝ} {ι₀ : Finset ι}
    (hc : ∀ j ∈ ι₀, 0 < c j) (hsum_c : ∑ j ∈ ι₀, c j = 1)
    (hsum_eq : ∀ s : ℕ, f s = ∑ j ∈ ι₀, c j * (ehrCount (C j) s : ℝ))
    (hlin : ∀ s : ℕ, |f s - L * (s : ℝ)| ≤ M)
    (hdich : ∀ j ∈ ι₀, (∀ s : ℕ, ehrCount (C j) (s + 1) ≤ ehrCount (C j) s + 1) ∨
      ∃ (d : ℕ) (ℓ : ℝ), 2 ≤ d ∧ 0 < ℓ ∧
        (∀ s : ℕ, 0 < s → ¬ d ∣ s → ehrCount (C j) s = 0) ∧
        (∀ k : ℕ, 0 < k → ((k * d : ℕ) : ℝ) * ℓ - 1 ≤ (ehrCount (C j) (k * d) : ℝ))) :
    ∀ j ∈ ι₀, ∀ s : ℕ, ehrCount (C j) (s + 1) ≤ ehrCount (C j) s + 1 := by
  classical
  let isGood (j : ι) : Prop := ∀ s : ℕ, ehrCount (C j) (s + 1) ≤ ehrCount (C j) s + 1
  let ι_good := ι₀.filter isGood; let ι_bad := ι₀.filter fun j ↦ ¬ isGood j
  suffices hbad_empty : ι_bad = ∅ by
    intro j hj; by_contra hnot
    exact Finset.notMem_empty j (hbad_empty ▸ Finset.mem_filter.mpr ⟨hj, hnot⟩)
  by_contra hne
  choose d ℓ hspec using fun j : ι ↦ (by
    by_cases hj : j ∈ ι_bad
    · rcases (hdich j (Finset.mem_filter.mp hj).1).resolve_left (Finset.mem_filter.mp hj).2 with
        ⟨d, ℓ, h⟩; exact ⟨d, ℓ, fun _ ↦ h⟩
    · exact ⟨1, 0, fun h ↦ (hj h).elim⟩ : ∃ (d : ℕ) (ℓ : ℝ), j ∈ ι_bad → 2 ≤ d ∧ 0 < ℓ ∧
      (∀ s, 0 < s → ¬ d ∣ s → ehrCount (C j) s = 0) ∧
      (∀ k, 0 < k → ((k * d : ℕ) : ℝ) * ℓ - 1 ≤ (ehrCount (C j) (k * d) : ℝ)))
  let D := ∏ j ∈ ι_bad, d j; let α := ∑ j ∈ ι_bad, c j * ℓ j
  have hD_pos : 0 < D := Finset.prod_pos fun j hj ↦ by have := (hspec j hj).1; omega
  have hα_pos : 0 < α := Finset.sum_pos
    (fun j hj ↦ mul_pos (hc j (Finset.mem_filter.mp hj).1) (hspec j hj).2.1)
    (Finset.ne_empty_iff_nonempty.mp hne)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M - L + 1) / ((D : ℝ) * α))
  let m := max N 1
  have hdiff_upper : f (m * D) - f (m * D + 1) ≤ 2 * M - L := by
    have h1 := (abs_le.mp (hlin (m * D))).2; have h2 := (abs_le.mp (hlin (m * D + 1))).1
    push_cast at h1 h2; linarith
  have hgood_lb : ∀ j ∈ ι_good, -c j ≤
      c j * ((ehrCount (C j) (m * D) : ℝ) - (ehrCount (C j) (m * D + 1) : ℝ)) := fun j hj ↦ by
    have : (ehrCount (C j) (m * D + 1) : ℝ) ≤ (ehrCount (C j) (m * D) : ℝ) + 1 := by
      exact_mod_cast (Finset.mem_filter.mp hj).2 (m * D)
    have := (hc j (Finset.mem_filter.mp hj).1).le; nlinarith
  have hbad_lb : ∀ j ∈ ι_bad, ((m * D : ℕ) : ℝ) * (c j * ℓ j) - c j ≤
      c j * ((ehrCount (C j) (m * D) : ℝ) - (ehrCount (C j) (m * D + 1) : ℝ)) := fun j hj ↦ by
    rcases Finset.dvd_prod_of_mem d hj with ⟨q, hq⟩
    have hD_eq : D = d j * q := hq
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ hD_pos.ne' (by rw [hD_eq, h0, mul_zero])
    have hmD_eq : m * D = (m * q) * d j := by rw [hD_eq]; ring
    have hndvd : ¬ d j ∣ (m * D + 1) := fun hdvd ↦ by
      have := (hspec j hj).1
      have := Nat.le_of_dvd Nat.one_pos ((Nat.dvd_add_right ⟨m * q, by rw [hmD_eq]; ring⟩).mp hdvd)
      omega
    have hlb := (hspec j hj).2.2.2 (m * q)
      (Nat.mul_pos (lt_of_lt_of_le Nat.one_pos (le_max_right N 1)) hq_pos)
    rw [← hmD_eq] at hlb
    rw [(hspec j hj).2.2.1 (m * D + 1) (Nat.succ_pos _) hndvd, Nat.cast_zero, sub_zero]
    have := (hc j (Finset.mem_filter.mp hj).1).le; nlinarith
  have hpart : ∀ g : ι → ℝ, ∑ j ∈ ι₀, g j = (∑ j ∈ ι_good, g j) + ∑ j ∈ ι_bad, g j := fun g ↦
    (Finset.sum_filter_add_sum_filter_not ι₀ isGood g).symm
  have hdiff_lower : ((m * D : ℕ) : ℝ) * α - 1 ≤ f (m * D) - f (m * D + 1) := by
    rw [hsum_eq (m * D), hsum_eq (m * D + 1), ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun j _ ↦ (mul_sub (c j) _ _).symm, hpart]
    have hg := Finset.sum_le_sum hgood_lb; rw [Finset.sum_neg_distrib] at hg
    have hb := Finset.sum_le_sum hbad_lb; rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hb
    have hcsum := hpart c; rw [hsum_c] at hcsum; dsimp only [α]; linarith
  have hm_gt := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1 : (N : ℝ) ≤ m)
  rw [div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hD_pos) hα_pos)] at hm_gt
  push_cast at hdiff_lower; linarith

/-- **Master positive-combination obstruction theorem**: no function $f : \mathbb{N} \to \mathbb{R}$
satisfying $f(0) = 1$, $f(1) = 0$, $|f(s) - Ls| \le M$ for all $s \in \mathbb{N}$, and
$f(s_0 + 1) - f(s_0) > 1$ for some $s_0 \in \mathbb{N}$ (necessarily $s_0 \ge 1$) can be expressed
as a finite nonnegative real linear combination $\sum_{j \in \iota} c_j\,\mathrm{ehr}_{C_j}(s)$ of
Ehrhart counts of arbitrary convex sets $C_j \subseteq \mathbb{R}^{\kappa_j}$ with finite integer
dilations. -/
theorem not_eq_pos_comb_convex_ehrCount
    {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ j, Finite (κ j)]
    (C : ∀ j, Set (κ j → ℝ)) (c : ι → ℝ) (f : ℕ → ℝ) (L M : ℝ) {s₀ : ℕ}
    (hc : ∀ j, 0 ≤ c j) (hconv : ∀ j, Convex ℝ (C j))
    (hfin : ∀ j s, (latticeSet (C j) s).Finite)
    (hf0 : f 0 = 1) (hf1 : f 1 = 0)
    (hlin : ∀ s : ℕ, |f s - L * (s : ℝ)| ≤ M) (hjump : 1 < f (s₀ + 1) - f s₀) :
    ¬ ∀ s : ℕ, f s = ∑ j : ι, c j * (ehrCount (C j) s : ℝ) := by
  classical
  intro heq
  let p : ι → Prop := fun j ↦ 0 < c j ∧ (C j).Nonempty
  let ι₀ : Finset ι := Finset.univ.filter p
  have hsum_eq : ∀ s : ℕ, f s = ∑ j ∈ ι₀, c j * (ehrCount (C j) s : ℝ) := fun s ↦ by
    rw [heq s, ← Finset.sum_subset (Finset.filter_subset p Finset.univ)]
    intro j _ hj; simp only [p, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hj
    rcases hj with hcle | hne
    · rw [le_antisymm (not_lt.mp hcle) (hc j), zero_mul]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, ehrCount_empty_eq, Nat.cast_zero, mul_zero]
  have hsum_c : ∑ j ∈ ι₀, c j = 1 :=
    (Finset.sum_congr rfl fun j hj ↦ by
      rw [ehrCount_zero (Finset.mem_filter.mp hj).2.2, Nat.cast_one, mul_one]).symm.trans
      (hsum_eq 0 ▸ hf0)
  have hL1_empty : ∀ j ∈ ι₀, latticeSet (C j) 1 = ∅ := fun j hj ↦ by
    have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hc k) (Nat.cast_nonneg _)).mp (by rw [← hsum_eq 1, hf1]) j hj
    exact (Set.ncard_eq_zero (hfin j 1)).mp (by
      rw [← ehrCount_def]; exact_mod_cast (mul_eq_zero.mp ht0).resolve_left
        (Finset.mem_filter.mp hj).2.1.ne')
  have hlin_j : ∀ j ∈ ι₀, ∃ K : ℝ, ∀ s : ℕ, (ehrCount (C j) s : ℝ) ≤ K * ((s : ℝ) + 1) :=
    fun j hj ↦ ⟨(max L 0 + max M 0) / c j, fun s ↦ by
      have hle_sum : c j * (ehrCount (C j) s : ℝ) ≤ f s := hsum_eq s ▸ Finset.single_le_sum
        (f := fun k ↦ c k * (ehrCount (C k) s : ℝ))
        (fun k _ ↦ mul_nonneg (hc k) (Nat.cast_nonneg _)) hj
      have hf_le : f s ≤ L * s + M := by linarith [(abs_le.mp (hlin s)).2]
      have hL := mul_le_mul_of_nonneg_right (le_max_left L 0) (Nat.cast_nonneg (α := ℝ) s)
      have hbound : L * s + M ≤ (max L 0 + max M 0) * ((s : ℝ) + 1) := by
        have := le_max_left M 0; have := le_max_right L 0; have := le_max_right M 0; nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (Finset.mem_filter.mp hj).2.1, mul_comm]
      exact hle_sum.trans (hf_le.trans hbound)⟩
  have hall_good := periodic_components_empty (fun j hj ↦ (Finset.mem_filter.mp hj).2.1) hsum_c
    hsum_eq hlin fun j hj ↦
      convex_ehrCount_linear_growth_dichotomy (hconv j) (hfin j) (hL1_empty j hj) (hlin_j j hj)
  have hstep_le : f (s₀ + 1) - f s₀ ≤ 1 := by
    rw [hsum_eq (s₀ + 1), hsum_eq s₀, ← Finset.sum_sub_distrib, ← hsum_c]
    exact Finset.sum_le_sum fun j hj ↦ by
      have : (ehrCount (C j) (s₀ + 1) : ℝ) ≤ (ehrCount (C j) s₀ : ℝ) + 1 := by
        exact_mod_cast hall_good j hj s₀
      have := hc j; nlinarith
  linarith

/-- Single-set specialization of `LatticePolytope.not_eq_pos_comb_convex_ehrCount`. -/
theorem not_eq_convex_ehrCount
    {κ : Type*} [Finite κ] (C : Set (κ → ℝ)) (f : ℕ → ℝ) (L M : ℝ) {s₀ : ℕ}
    (hconv : Convex ℝ C) (hfin : ∀ s : ℕ, (latticeSet C s).Finite)
    (hf0 : f 0 = 1) (hf1 : f 1 = 0)
    (hlin : ∀ s : ℕ, |f s - L * (s : ℝ)| ≤ M) (hjump : 1 < f (s₀ + 1) - f s₀) :
    ¬ ∀ s : ℕ, f s = (ehrCount C s : ℝ) := fun h ↦
  not_eq_pos_comb_convex_ehrCount (ι := Unit) (κ := fun _ ↦ κ)
    (fun _ ↦ C) (fun _ ↦ 1) f L M (fun _ ↦ zero_le_one) (fun _ ↦ hconv) (fun _ ↦ hfin)
    hf0 hf1 hlin hjump fun s ↦ by
      simpa only [Finset.univ_unique, Finset.sum_singleton, one_mul] using h s

end MasterObstruction

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive 1D witness on `Fin 2 → ℝ`: $[0, 1] \times \{0\}$ is convex, has finite lattice sets
with $\mathrm{ehr}(s) = s + 1$, and has collinear rational dilation points. -/
theorem unitSegment_collinear_witness :
    let S : Set (Fin 2 → ℝ) := {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 = 0}
    Convex ℝ S ∧ (∀ s : ℕ, ehrCount S s = s + 1) ∧ Collinear ℝ (rationalDilationPoints S) := by
  let S : Set (Fin 2 → ℝ) := {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 = 0}
  have hconv : Convex ℝ S := fun _ hx _ hy _ _ ha hb hab ↦
    ⟨convex_Icc (0 : ℝ) 1 hx.1 hy.1 ha hb hab, by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2, hy.2, mul_zero, add_zero]⟩
  have hw0 : (![1, 0] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hcorr : ∀ s z, z ∈ latticeSet S s ↔
      ∃ t : ℤ, z = 0 + t • ![1, 0] ∧ (t : ℝ) ∈ (s : ℝ) • Set.Icc (0 : ℝ) 1 := fun s z ↦ by
    rw [mem_latticeSet, Set.mem_smul_set]
    refine ⟨fun ⟨x, ⟨hx0, hx1⟩, hxz⟩ ↦ ⟨z 0, funext fun i ↦ ?_, x 0, hx0, congrFun hxz 0⟩,
      fun ⟨t, hzt, x, hx, hxt⟩ ↦ ⟨![x, 0], ⟨hx, rfl⟩, funext fun i ↦ ?_⟩⟩
    · fin_cases i
      · simp
      · have h1 : (0 : ℝ) = z 1 := by simpa [hx1] using congrFun hxz 1
        change z 1 = 0 + z 0 * 0
        rw [mul_zero, add_zero]; exact_mod_cast h1.symm
    · subst hzt; fin_cases i <;> [simpa using hxt; simp]
  have hIcc : ∀ s : ℕ, {t : ℤ | (t : ℝ) ∈ (s : ℝ) • Set.Icc (0 : ℝ) 1} =
      (Finset.Icc (0 : ℤ) s : Set ℤ) := fun s ↦ Set.ext fun t ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, Set.mem_Icc, Finset.mem_coe,
      Finset.mem_Icc]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · refine ⟨fun ⟨_, _, h⟩ ↦ ?_, fun ⟨_, h2⟩ ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩⟩
      · have : t = 0 := by exact_mod_cast (by simpa using h : (0 : ℝ) = t).symm
        omega
      · have ht0 : t = 0 := by rw [Nat.cast_zero] at h2; omega
        simp [ht0]
    · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
      exact ⟨fun ⟨x, ⟨h0, h1⟩, hxt⟩ ↦
        ⟨by exact_mod_cast (hxt ▸ mul_nonneg hs_pos.le h0 : (0 : ℝ) ≤ t),
         by exact_mod_cast (hxt ▸ (mul_le_mul_of_nonneg_left h1 hs_pos.le).trans_eq (mul_one _) :
           (t : ℝ) ≤ s)⟩,
        fun ⟨h0, h1⟩ ↦ ⟨(t : ℝ) / s, ⟨div_nonneg (by exact_mod_cast h0) hs_pos.le,
          (div_le_one hs_pos).mpr (by exact_mod_cast h1)⟩, mul_div_cancel₀ _ hs_pos.ne'⟩⟩
  have hehr : ∀ s : ℕ, ehrCount S s = s + 1 := fun s ↦ by
    rw [(ehrCount_eq_ncard_of_line_correspondence hw0 (hcorr s)).1, hIcc s, Set.ncard_coe_finset,
      Int.card_Icc]; omega
  exact ⟨hconv, hehr, collinear_rationalDilationPoints_of_linear_growth hconv
    (fun s ↦ (ehrCount_eq_ncard_of_line_correspondence hw0 (hcorr s)).2.mpr
      (hIcc s ▸ Finset.finite_toSet _))
    ⟨1, fun s ↦ by rw [hehr s]; push_cast; linarith⟩⟩

/-- Positive 2D witness on `Fin 2 → ℝ`: $[0, 1]^2$ is convex and contains the affinely independent
rational dilation points $0, e_0, e_1$, witnessing `triangle_quadratic_lower_bound`. -/
theorem unitSquare_quadratic_witness :
    let S : Set (Fin 2 → ℝ) := {x | ∀ i, x i ∈ Set.Icc 0 1}
    Convex ℝ S ∧ ((0 : Fin 2 → ℝ) ∈ rationalDilationPoints S) ∧
      (![(1 : ℝ), 0] ∈ rationalDilationPoints S) ∧ (![(0 : ℝ), 1] ∈ rationalDilationPoints S) ∧
      LinearIndependent ℝ ![(![(1 : ℝ), 0] : Fin 2 → ℝ) - 0, ![(0 : ℝ), 1] - 0] ∧
      ∃ D : ℕ, 0 < D ∧ ∀ t : ℕ, (t + 1) * (t + 2) / 2 ≤ ehrCount S (t * D) := by
  let S : Set (Fin 2 → ℝ) := {x | ∀ i, x i ∈ Set.Icc 0 1}
  have hconv : Convex ℝ S := fun _ hx _ hy _ _ ha hb hab i ↦
    convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab
  have hmem : ∀ z : Fin 2 → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) → intCast z ∈ rationalDilationPoints S :=
    fun z hz ↦ mem_rationalDilationPoints_iff_mem_and_smul.mpr ⟨fun i ↦ by
      rw [intCast_apply]; exact ⟨by exact_mod_cast (hz i).1, by exact_mod_cast (hz i).2⟩,
      1, Nat.one_pos, z, by simp⟩
  have hp₀ : (0 : Fin 2 → ℝ) ∈ rationalDilationPoints S :=
    intCast_zero ▸ hmem 0 (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
  have hp₁ : ![(1 : ℝ), 0] ∈ rationalDilationPoints S :=
    (show intCast (![1, 0] : Fin 2 → ℤ) = ![1, 0] by funext i; fin_cases i <;> simp) ▸
      hmem ![1, 0] (fun i ↦ by fin_cases i <;> decide)
  have hp₂ : ![(0 : ℝ), 1] ∈ rationalDilationPoints S :=
    (show intCast (![0, 1] : Fin 2 → ℤ) = ![0, 1] by funext i; fin_cases i <;> simp) ▸
      hmem ![0, 1] (fun i ↦ by fin_cases i <;> decide)
  have hli : LinearIndependent ℝ ![(![(1 : ℝ), 0] : Fin 2 → ℝ) - 0, ![(0 : ℝ), 1] - 0] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fin.sum_univ_two] at hg
    fin_cases i <;> [simpa using congrFun hg 0; simpa using congrFun hg 1]
  have hfin : ∀ s : ℕ, (latticeSet S s).Finite := fun s ↦
    (Set.Finite.pi fun _ : Fin 2 ↦ Set.finite_Icc (0 : ℤ) s).subset fun z ⟨x, hx, hxz⟩ i _ ↦
      ⟨by exact_mod_cast (congrFun hxz i ▸ mul_nonneg (Nat.cast_nonneg s) (hx i).1 : (0 : ℝ) ≤ z i),
       by exact_mod_cast (congrFun hxz i ▸ (mul_le_mul_of_nonneg_left (hx i).2
         (Nat.cast_nonneg s)).trans_eq (mul_one _) : (z i : ℝ) ≤ s)⟩
  rcases triangle_quadratic_lower_bound hconv hp₀ hp₁ hp₂ hli with ⟨D, hD, hquad⟩
  exact ⟨hconv, hp₀, hp₁, hp₂, hli, D, hD, fun t ↦ hquad t (hfin (t * D))⟩

/-- Non-tautology witness: $(\sqrt{2}/2, 0) \in [0, 1]^2$ is not a rational dilation point. -/
theorem unitSquare_irrational_not_mem_rationalDilationPoints :
    let S : Set (Fin 2 → ℝ) := {x | ∀ i, x i ∈ Set.Icc 0 1}
    ![Real.sqrt 2 / 2, 0] ∈ S ∧ ![Real.sqrt 2 / 2, 0] ∉ rationalDilationPoints S := by
  refine ⟨fun i ↦ ?_, fun hmem ↦ ?_⟩
  · fin_cases i
    · dsimp; exact ⟨by positivity, by
        linarith [Real.sqrt_le_iff.mpr (by norm_num : (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 ^ 2)]⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · rcases mem_rationalDilationPoints_iff_mem_and_smul.mp hmem with ⟨_, s, hs, z, hsz⟩
    have h0 : (s : ℝ) * (Real.sqrt 2 / 2) = z 0 := by simpa using congrFun hsz 0
    exact irrational_sqrt_two ⟨(2 * z 0 : ℚ) / s, by
      push_cast; field_simp [Nat.cast_ne_zero.mpr hs.ne']; linarith⟩

/-- Sharpness witness for 1D convex sets disjoint from $\mathbb{Z}$: $(0, 1)$ satisfies
$|s(0, 1) \cap \mathbb{Z}| = s - 1$ for all $s \ge 1$, achieving step jump $1$. -/
theorem openUnitInterval_step_witness (s : ℕ) (hs : 1 ≤ s) :
    Set.ncard {t : ℤ | (t : ℝ) ∈ (s : ℝ) • Set.Ioo (0 : ℝ) 1} = s - 1 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hset : {t : ℤ | (t : ℝ) ∈ (s : ℝ) • Set.Ioo (0 : ℝ) 1} =
      (Finset.Ico (1 : ℤ) s : Set ℤ) := Set.ext fun t ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, Set.mem_Ioo, Finset.mem_coe,
      Finset.mem_Ico]
    refine ⟨fun ⟨x, ⟨h0, h1⟩, htx⟩ ↦ ?_, fun ⟨h1, hlt⟩ ↦
      ⟨(t : ℝ) / s, ⟨div_pos (by exact_mod_cast (by omega : (0 : ℤ) < t)) hs_pos,
        (div_lt_one hs_pos).mpr (by exact_mod_cast hlt)⟩, mul_div_cancel₀ _ hs_pos.ne'⟩⟩
    have : (0 : ℤ) < t := by exact_mod_cast (htx ▸ mul_pos hs_pos h0 : (0 : ℝ) < t)
    have : t < (s : ℤ) := by
      exact_mod_cast (htx ▸ (mul_lt_mul_of_pos_left h1 hs_pos).trans_eq (mul_one _) : (t : ℝ) < s)
    omega
  rw [hset, Set.ncard_coe_finset, Int.card_Ico]; omega

/-- Negative witness for `not_eq_pos_comb_convex_ehrCount`:
$f(s) = \lfloor s / 3 \rfloor + \mathbf{1}_{2 \mid s}$ satisfies $f(0) = 1$, $f(1) = 0$,
$|f(s) - s / 3| \le 1$, and $f(6) - f(5) = 2 > 1$, so it is not a finite nonnegative linear
combination of Ehrhart counts of convex sets with finite lattice sets in any dimensions. -/
theorem stepJumpSeq_not_eq_pos_comb_convex_ehrCount
    {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ j, Finite (κ j)]
    (C : ∀ j, Set (κ j → ℝ)) (c : ι → ℝ) (hc : ∀ j, 0 ≤ c j) (hconv : ∀ j, Convex ℝ (C j))
    (hfin : ∀ j s, (latticeSet (C j) s).Finite) :
    ¬ ∀ s : ℕ, ((s / 3 : ℕ) : ℝ) + (if Even s then 1 else 0) =
      ∑ j : ι, c j * (ehrCount (C j) s : ℝ) := by
  let f : ℕ → ℝ := fun s ↦ ((s / 3 : ℕ) : ℝ) + if Even s then 1 else 0
  refine not_eq_pos_comb_convex_ehrCount C c f (1 / 3) 1 (s₀ := 5) hc hconv hfin
    (by simp [f]) (by simp [f]) (fun s ↦ ?_) ?_
  · have : (s : ℝ) = 3 * ((s / 3 : ℕ) : ℝ) + ((s % 3 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod s 3).symm
    have : ((s % 3 : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt s (by norm_num : 0 < 3))
    have : (0 : ℝ) ≤ ((s % 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [f]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · dsimp only [f]; simp only [show Even (6 : ℕ) by decide, show ¬ Even (5 : ℕ) by decide,
      ↓reduceIte]; norm_num

end Witnesses

end LatticePolytope
