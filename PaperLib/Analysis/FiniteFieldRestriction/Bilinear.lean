module

public import PaperLib.Analysis.FiniteFieldRestriction.GaussKernel
public import PaperLib.Combinatorics.FiniteFieldIncidence.Configurations

import Mathlib.Tactic.Positivity

/-!
# Epsilon-Removal and Three-Dimensional Bilinear Paraboloid Restriction

Planar coordinate bridge between `Fin 2 → F` and `F × F`, the finite-field paraboloid
epsilon-removal lemma (with its dual Fourier extension corollary) in arbitrary dimension
$m + 1 \ge 2$, and the three-dimensional bilinear Mockenhaupt--Tao restriction decomposition
relating horizontal slice kernel convolutions to planar rectangles, nondegenerate trapezoids, and
the bilinear configuration bound $\mathcal{B}(A, B)$.

## Main declarations

* `FiniteFieldRestriction.fin2EquivProd`, `FiniteFieldRestriction.dotProd_eq_dotProd2`,
  `FiniteFieldRestriction.planarSliceSupport`,
  `FiniteFieldRestriction.sum_card_planarSliceSupport`: canonical coordinate equivalence
  `(Fin 2 → F) ≃ F × F`, dot-product bridge to `FiniteFieldIncidence.dotProd2`, and planar
  slice support projection with cardinality partition.
* `FiniteFieldRestriction.epsRemovalExponent`, `FiniteFieldRestriction.epsRemovalConst`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_of_eps_bound`,
  `FiniteFieldRestriction.paraboloidExt_le_of_eps_bound`: pointwise-in-$F$ epsilon-removal lemma
  converting restricted-type bounds with $q^\varepsilon$ loss into uniform strong-type
  $L^s \to L^2(P_{m + 1}, d\sigma)$ restriction and dual $L^2(P_{m + 1}, d\sigma) \to L^r$
  extension estimates with constants independent of $|F|$.
* `FiniteFieldRestriction.sliceConv`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_bilinear`,
  `FiniteFieldRestriction.ffLpNorm_four_sliceConv_pow_four_le_rectangleCount`,
  `FiniteFieldRestriction.ffLpNorm_two_sliceConv_mul_sq_le_trapezoidCount`,
  `FiniteFieldRestriction.ffLpNorm_two_sliceConv_mul_sq_le_bilinearConfigBound`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_reduced_bilinear`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_sum_rectangleCount_rpow_one_fourth`:
  horizontal slice kernel convolutions, the bilinear Mockenhaupt--Tao inequality, the linear
  rectangle bound, the off-diagonal bilinear trapezoid and $\mathcal{B}(G_z, G_{z'})$ bounds, and
  the reduced bilinear restriction inequality.

## References

* Mark Lewko, *A bilinear approach to the finite field restriction problem, II*,
  arXiv:2606.22882 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators
open FiniteFieldIncidence

namespace FiniteFieldRestriction

/-! ### 1. Planar Coordinate Bridge `(Fin 2 → F) ≃ F × F` -/

section PlanarBridge

/-- Canonical coordinate equivalence `(Fin 2 → F) ≃ F × F` sending `v` to `(v 0, v 1)`. -/
def fin2EquivProd (F : Type*) : (Fin 2 → F) ≃ F × F where
  toFun v := (v 0, v 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    ext <;> rfl

@[simp, grind =] theorem fin2EquivProd_apply {F : Type*} (v : Fin 2 → F) :
    fin2EquivProd F v = (v 0, v 1) := rfl

@[simp, grind =] theorem fin2EquivProd_symm_apply_zero {F : Type*} (p : F × F) :
    (fin2EquivProd F).symm p 0 = p.1 := rfl

@[simp, grind =] theorem fin2EquivProd_symm_apply_one {F : Type*} (p : F × F) :
    (fin2EquivProd F).symm p 1 = p.2 := rfl

@[simp] theorem fin2EquivProd_zero {F : Type*} [Zero F] :
    fin2EquivProd F (0 : Fin 2 → F) = (0, 0) := rfl

@[simp] theorem fin2EquivProd_add {F : Type*} [Add F] (u v : Fin 2 → F) :
    fin2EquivProd F (u + v) = fin2EquivProd F u + fin2EquivProd F v := rfl

@[simp] theorem fin2EquivProd_sub {F : Type*} [Sub F] (u v : Fin 2 → F) :
    fin2EquivProd F (u - v) = fin2EquivProd F u - fin2EquivProd F v := rfl

@[simp] theorem fin2EquivProd_neg {F : Type*} [Neg F] (u : Fin 2 → F) :
    fin2EquivProd F (-u) = -fin2EquivProd F u := rfl

@[simp] theorem fin2EquivProd_smul {F : Type*} [Mul F] (c : F) (u : Fin 2 → F) :
    fin2EquivProd F (c • u) = c • fin2EquivProd F u := rfl

/-- The canonical coordinate equivalence `fin2EquivProd` identifies `FiniteFieldRestriction.dotProd`
on `Fin 2 → F` with `FiniteFieldIncidence.dotProd2` on `F × F`. -/
theorem dotProd_eq_dotProd2 {F : Type*} [CommSemiring F] (u v : Fin 2 → F) :
    dotProd u v = dotProd2 (fin2EquivProd F u) (fin2EquivProd F v) := by
  simp [dotProd_def, dotProd2_def, Fin.sum_univ_two]

@[simp] theorem dotProd_fin2EquivProd_symm {F : Type*} [CommSemiring F] (p q : F × F) :
    dotProd ((fin2EquivProd F).symm p) ((fin2EquivProd F).symm q) = dotProd2 p q := by
  rw [dotProd_eq_dotProd2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Horizontal slice support $G_z \subseteq F \times F$ of a three-dimensional subset
$G \subseteq (\mathrm{Fin}\,2 \to F) \times F$ at height $z \in F$, transported along
`fin2EquivProd`. -/
def planarSliceSupport {F : Type*} [DecidableEq F]
    (G : Finset ((Fin 2 → F) × F)) (z : F) : Finset (F × F) :=
  (sliceSupport G z).map (fin2EquivProd F).toEmbedding

theorem planarSliceSupport_def {F : Type*} [DecidableEq F]
    (G : Finset ((Fin 2 → F) × F)) (z : F) :
    planarSliceSupport G z = (sliceSupport G z).map (fin2EquivProd F).toEmbedding := rfl

@[simp, grind =] theorem mem_planarSliceSupport_iff {F : Type*} [DecidableEq F]
    {G : Finset ((Fin 2 → F) × F)} {z : F} {p : F × F} :
    p ∈ planarSliceSupport G z ↔ ((fin2EquivProd F).symm p, z) ∈ G := by
  simp only [planarSliceSupport, Finset.mem_map, Equiv.toEmbedding_apply, mem_sliceSupport_iff]
  exact ⟨fun ⟨u, hu, hup⟩ ↦ hup ▸ (fin2EquivProd F).symm_apply_apply u ▸ hu,
    fun hp ↦ ⟨(fin2EquivProd F).symm p, hp, (fin2EquivProd F).apply_symm_apply p⟩⟩

@[simp] theorem card_planarSliceSupport {F : Type*} [DecidableEq F]
    (G : Finset ((Fin 2 → F) × F)) (z : F) :
    (planarSliceSupport G z).card = (sliceSupport G z).card :=
  Finset.card_map _

/-- The planar horizontal slice supports partition $G$: $\sum_{z \in F} |G_z| = |G|$. -/
theorem sum_card_planarSliceSupport {F : Type*} [Fintype F] [DecidableEq F]
    (G : Finset ((Fin 2 → F) × F)) :
    ∑ z : F, (planarSliceSupport G z).card = G.card := by
  simp_rw [card_planarSliceSupport, sum_card_sliceSupport]

/-- Each planar slice support has cardinality at most $|G|$. -/
theorem card_planarSliceSupport_le_card {F : Type*} [DecidableEq F]
    (G : Finset ((Fin 2 → F) × F)) (z : F) :
    (planarSliceSupport G z).card ≤ G.card :=
  Finset.card_le_card_of_injOn (fun p ↦ ((fin2EquivProd F).symm p, z))
    (fun _ hp ↦ mem_planarSliceSupport_iff.mp hp)
    (fun _ _ _ _ h ↦ (fin2EquivProd F).symm.injective (Prod.mk.inj h).1)

/-- Hölder bound on fractional moments of horizontal slice cardinalities: for $0 < r < 1$,
$\sum_{z \in F} |G_z|^r \le |F|^{1 - r} |G|^r$. -/
theorem sum_rpow_card_planarSliceSupport_le {F : Type*} [Fintype F] [DecidableEq F]
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (G : Finset ((Fin 2 → F) × F)) :
    ∑ z : F, ((planarSliceSupport G z).card : ℝ) ^ r ≤
      (Fintype.card F : ℝ) ^ (1 - r) * (G.card : ℝ) ^ r := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr₁
  have hpq : ((1 - r)⁻¹).HolderConjugate r⁻¹ := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_inv₀ h1mr).mpr (by linarith), ?_⟩
    rw [inv_inv, inv_inv, sub_add_cancel]
  have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset F) hpq
    (f := fun _ ↦ (1 : ℝ)) (g := fun z ↦ ((planarSliceSupport G z).card : ℝ) ^ r)
    (fun _ _ ↦ zero_le_one) (fun z _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) r)
  have hterm : ∀ z : F, (((planarSliceSupport G z).card : ℝ) ^ r) ^ r⁻¹ =
      ((planarSliceSupport G z).card : ℝ) := fun z ↦ by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hr₀.ne', Real.rpow_one]
  simp only [one_mul, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    one_div, inv_inv, hterm, ← Nat.cast_sum, sum_card_planarSliceSupport] at hcs
  exact hcs

end PlanarBridge

/-! ### 2. Epsilon-Removal Lemma and Dual Extension Corollary -/

section EpsilonRemoval

/-- Intermediate exponent $s_1 = \min\bigl((s + s_0)/2,\, 2\bigr)$ used in the dyadic
epsilon-removal proof. -/
noncomputable def epsRemovalMidExponent (s₀ s : ℝ) : ℝ := min ((s + s₀) / 2) 2

theorem epsRemovalMidExponent_def (s₀ s : ℝ) :
    epsRemovalMidExponent s₀ s = min ((s + s₀) / 2) 2 := rfl

private lemma lt_epsRemovalMidExponent {s₀ s : ℝ} (hss₀ : s < s₀) (hs2 : s < 2) :
    s < epsRemovalMidExponent s₀ s := lt_min (by linarith) hs2

private lemma epsRemovalMidExponent_lt {s₀ s : ℝ} (hss₀ : s < s₀) :
    epsRemovalMidExponent s₀ s < s₀ := by
  by_cases hs₀2 : s₀ ≤ 2
  · exact (min_le_left _ _).trans_lt (by linarith)
  · exact (min_le_right _ _).trans_lt (not_le.mp hs₀2)

/-- Explicit positive exponent $\varepsilon(m, s_0, s) = \frac{m}{4}(s_1^{-1} - s_0^{-1})$
at which the restricted-type hypothesis is invoked in the epsilon-removal lemma. -/
noncomputable def epsRemovalExponent (m : ℕ) (s₀ s : ℝ) : ℝ :=
  (m : ℝ) / 4 * (1 / epsRemovalMidExponent s₀ s - 1 / s₀)

theorem epsRemovalExponent_def (m : ℕ) (s₀ s : ℝ) :
    epsRemovalExponent m s₀ s =
      (m : ℝ) / 4 * (1 / epsRemovalMidExponent s₀ s - 1 / s₀) := rfl

/-- Positivity of `epsRemovalExponent` for $m \ge 1$ and $1 \le s < \min(s_0, 2)$. -/
theorem epsRemovalExponent_pos {m : ℕ} (hm : 1 ≤ m) {s₀ s : ℝ}
    (hs1 : 1 ≤ s) (hss₀ : s < s₀) (hs2 : s < 2) :
    0 < epsRemovalExponent m s₀ s := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hs₁_pos : 0 < epsRemovalMidExponent s₀ s :=
    (lt_of_lt_of_le zero_lt_one hs1).trans (lt_epsRemovalMidExponent hss₀ hs2)
  have hdiff : 0 < 1 / epsRemovalMidExponent s₀ s - 1 / s₀ :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hs₁_pos (epsRemovalMidExponent_lt hss₀))
  rw [epsRemovalExponent_def]; positivity

/-- Explicit field-independent constant produced by the dyadic epsilon-removal argument. -/
noncomputable def epsRemovalConst (s₀ s Cε : ℝ) : ℝ :=
  (2 + Cε) * (2 : ℝ) ^ (s / epsRemovalMidExponent s₀ s) /
    (1 - (2 : ℝ) ^ (-(1 - s / epsRemovalMidExponent s₀ s)))

theorem epsRemovalConst_def (s₀ s Cε : ℝ) :
    epsRemovalConst s₀ s Cε =
      (2 + Cε) * (2 : ℝ) ^ (s / epsRemovalMidExponent s₀ s) /
        (1 - (2 : ℝ) ^ (-(1 - s / epsRemovalMidExponent s₀ s))) := rfl

/-- Positivity of `epsRemovalConst` whenever $1 \le s < \min(s_0, 2)$ and $C_\varepsilon \ge 0$. -/
theorem epsRemovalConst_pos {s₀ s Cε : ℝ} (hs1 : 1 ≤ s) (hss₀ : s < s₀) (hs2 : s < 2)
    (hC : 0 ≤ Cε) :
    0 < epsRemovalConst s₀ s Cε := by
  have hs₁_gt : s < epsRemovalMidExponent s₀ s := lt_epsRemovalMidExponent hss₀ hs2
  have hs₁_pos : 0 < epsRemovalMidExponent s₀ s :=
    (lt_of_lt_of_le zero_lt_one hs1).trans hs₁_gt
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(1 - s / epsRemovalMidExponent s₀ s)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (by linarith [(div_lt_one hs₁_pos).mpr hs₁_gt]))
  rw [epsRemovalConst_def]; positivity

private lemma geom_sum_le_inv {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ρ ^ k ≤ (1 - ρ)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hρ1)]
  linarith [geom_sum_mul ρ N, pow_nonneg hρ0 N]

private lemma exists_dyadic_cutoff {α : Type*} [Finite α] (f : α → ℂ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : α, f x ≠ 0 → (2 : ℝ) ^ (-(N : ℤ)) < ‖f x‖ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hex : ∀ x : α, ∃ n : ℕ, f x ≠ 0 → (2 : ℝ) ^ (-(n : ℤ)) < ‖f x‖ := fun x ↦ by
    by_cases hx : f x = 0
    · exact ⟨0, fun h ↦ absurd hx h⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt ‖f x‖⁻¹
      refine ⟨n, fun _ ↦ ?_⟩
      have h2n : ‖f x‖⁻¹ < (2 : ℝ) ^ n :=
        hn.trans (by exact_mod_cast Nat.lt_two_pow_self)
      rw [zpow_neg, zpow_natCast]
      exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr
        ((inv_lt_iff_one_lt_mul₀ (norm_pos_iff.mpr hx)).mp h2n |> fun h ↦ by linarith)
  choose n hn using hex
  refine ⟨Finset.univ.sup n + 1, Nat.succ_pos _, fun x hx ↦ ?_⟩
  have hle : n x ≤ Finset.univ.sup n + 1 :=
    (Finset.le_sup (f := n) (Finset.mem_univ x)).trans (Nat.le_succ _)
  have hmono :
      (2 : ℝ) ^ (-((Finset.univ.sup n + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(n x : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hle)
  exact hmono.trans_lt (hn x hx)

private lemma dyadic_level_decomp {α : Type*} [Finite α] {f : α → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ N : ℕ, f = ∑ k ∈ Finset.range N, fun x ↦
      if (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < ‖f x‖ ∧ ‖f x‖ ≤ (2 : ℝ) ^ (-(k : ℤ))
      then f x else 0 := by
  classical
  obtain ⟨N, hN_pos, hN⟩ := exists_dyadic_cutoff f
  refine ⟨N, ?_⟩
  ext x; rw [Finset.sum_apply]
  by_cases hfx : f x = 0
  · rw [hfx]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hcond
    · exfalso
      exact (zpow_pos (by norm_num : (0 : ℝ) < 2) _).not_ge
        (by simpa [hfx] using hcond.1.le)
    · rfl
  · have hex : ∃ j : ℕ, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) < ‖f x‖ :=
      ⟨N - 1, by simpa [Nat.sub_add_cancel hN_pos] using hN x hfx⟩
    let k₀ := Nat.find hex
    have hk₀_lt : k₀ < N := by
      have hle : k₀ ≤ N - 1 := Nat.find_min' hex
        (by simpa [Nat.sub_add_cancel hN_pos] using hN x hfx)
      omega
    have hk₀_lo : (2 : ℝ) ^ (-((k₀ + 1 : ℕ) : ℤ)) < ‖f x‖ := Nat.find_spec hex
    have hk₀_hi : ‖f x‖ ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) := by
      cases hk : k₀ with
      | zero => simpa using hf x
      | succ j => exact not_lt.mp (Nat.find_min hex (show j < k₀ by omega))
    have huniq : ∀ k, ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < ‖f x‖ ∧
        ‖f x‖ ≤ (2 : ℝ) ^ (-(k : ℤ))) ↔ k = k₀ := fun k ↦ by
      refine ⟨fun ⟨hlo, hhi⟩ ↦ by_contra fun hne ↦ ?_,
        fun h ↦ h ▸ ⟨hk₀_lo, hk₀_hi⟩⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (2 : ℝ) ^ (-(k₀ : ℤ)) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hlt)
        linarith
      · have : (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-((k₀ + 1 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hgt)
        linarith
    rw [Finset.sum_eq_single k₀]
    · simp only [hk₀_lo, hk₀_hi, and_self, ↓reduceIte]
    · intro k _ hk; simp only [(huniq k).not.mpr hk, ↓reduceIte]
    · intro hk; exact absurd (Finset.mem_range.mpr hk₀_lt) hk

private lemma eps_removal_level_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 1 ≤ m) (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {s₀ s : ℝ}
    (hs1 : 1 ≤ s) (hss₀ : s < s₀) (hs2 : s < 2) (C : ℝ → ℝ)
    (hC_nonneg : ∀ ε > 0, 0 ≤ C ε)
    (h_eps : ∀ ε > 0, ∀ (G : Finset ((Fin m → F) × F)) (g : (Fin m → F) × F → ℂ),
      (∀ x ∉ G, g x = 0) → (∀ x ∈ G, (1 / 2 : ℝ) ≤ ‖g x‖ ∧ ‖g x‖ ≤ 2) →
      paraboloidLpNorm 2 (ffFourier e g) ≤
        C ε * (Fintype.card F : ℝ) ^ ε * (G.card : ℝ) ^ (1 / s₀))
    {G : Finset ((Fin m → F) × F)} {h : (Fin m → F) × F → ℂ}
    (hzero : ∀ x ∉ G, h x = 0)
    (hbounds : ∀ x ∈ G, (1 / 2 : ℝ) ≤ ‖h x‖ ∧ ‖h x‖ ≤ 1) :
    paraboloidLpNorm 2 (ffFourier e h) ≤
      (2 + C (epsRemovalExponent m s₀ s)) *
        (G.card : ℝ) ^ (1 / epsRemovalMidExponent s₀ s) := by
  set s₁ : ℝ := epsRemovalMidExponent s₀ s; set ε : ℝ := epsRemovalExponent m s₀ s
  have hs₁_gt : s < s₁ := lt_epsRemovalMidExponent hss₀ hs2
  have hs₁_lt : s₁ < s₀ := epsRemovalMidExponent_lt hss₀
  have hs₁_le2 : s₁ ≤ 2 := min_le_right _ _
  have hs₁_pos : 0 < s₁ := (lt_of_lt_of_le zero_lt_one hs1).trans hs₁_gt
  have hε_pos : 0 < ε := epsRemovalExponent_pos hm hs1 hss₀ hs2
  have hCε_nn : 0 ≤ C ε := hC_nonneg ε hε_pos
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : (1 : ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  by_cases hG0 : G.card = 0
  · have hh0 : h = 0 := by ext x; exact hzero x (by simp [Finset.card_eq_zero.mp hG0])
    rw [hh0, show ffFourier e (0 : (Fin m → F) × F → ℂ) = 0 by ext ξ; simp,
      paraboloidLpNorm_zero (by norm_num)]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hG_ge1 : (1 : ℝ) ≤ G.card := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hG0)
  have hG_pos : (0 : ℝ) < G.card := lt_of_lt_of_le zero_lt_one hG_ge1
  by_cases hsmall : (G.card : ℝ) ≤ (Fintype.card F : ℝ) ^ ((m : ℝ) / 4)
  · have hle1 : ∀ x, ‖h x‖ ≤ if x ∈ G then (1 : ℝ) else 0 := fun x ↦ by
      by_cases hx : x ∈ G
      · simpa [hx] using (hbounds x hx).2
      · simp [hx, hzero x hx]
    have hst := paraboloidLpNorm_two_ffFourier_le_add_ffLpNorm_one hF he h
    have hh2 : ffLpNorm 2 h ≤ (G.card : ℝ) ^ (1 / 2 : ℝ) := by
      simpa using ffLpNorm_le_of_support_bound (r := 2) (by norm_num) zero_le_one hle1
    have hh1 : ffLpNorm 1 h ≤ (G.card : ℝ) := by
      simpa using ffLpNorm_le_of_support_bound (r := 1) (by norm_num) zero_le_one hle1
    have hterm1 : (G.card : ℝ) ^ (1 / 2 : ℝ) ≤ (G.card : ℝ) ^ (1 / s₁) :=
      Real.rpow_le_rpow_of_exponent_le hG_ge1 (one_div_le_one_div_of_le hs₁_pos hs₁_le2)
    have hexp_nn : 0 ≤ 1 - 1 / s₁ := by linarith [(div_le_one hs₁_pos).mpr (hs1.trans hs₁_gt.le)]
    have hq_le1 : (Fintype.card F : ℝ) ^ (-(m : ℝ) / 4) *
        ((Fintype.card F : ℝ) ^ ((m : ℝ) / 4)) ^ (1 - 1 / s₁) ≤ 1 := by
      rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
      refine Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 ?_
      have : (-(m : ℝ) / 4) + (m : ℝ) / 4 * (1 - 1 / s₁) = -((m : ℝ) / (4 * s₁)) := by
        field_simp [hs₁_pos.ne']; ring
      rw [this]; exact neg_nonpos.mpr (by positivity)
    have hterm2 : (Fintype.card F : ℝ) ^ (-(m : ℝ) / 4) * (G.card : ℝ) ≤
        (G.card : ℝ) ^ (1 / s₁) := by
      calc (Fintype.card F : ℝ) ^ (-(m : ℝ) / 4) * (G.card : ℝ)
          = ((Fintype.card F : ℝ) ^ (-(m : ℝ) / 4) * (G.card : ℝ) ^ (1 - 1 / s₁)) *
              (G.card : ℝ) ^ (1 / s₁) := by
            rw [mul_assoc, ← Real.rpow_add hG_pos, sub_add_cancel, Real.rpow_one]
        _ ≤ ((Fintype.card F : ℝ) ^ (-(m : ℝ) / 4) *
              ((Fintype.card F : ℝ) ^ ((m : ℝ) / 4)) ^ (1 - 1 / s₁)) *
              (G.card : ℝ) ^ (1 / s₁) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hG_pos.le hsmall hexp_nn)
                (Real.rpow_nonneg hq_pos.le _)) (Real.rpow_nonneg hG_pos.le _)
        _ ≤ 1 * (G.card : ℝ) ^ (1 / s₁) :=
            mul_le_mul_of_nonneg_right hq_le1 (Real.rpow_nonneg hG_pos.le _)
        _ = (G.card : ℝ) ^ (1 / s₁) := one_mul _
    have hmul1 := mul_le_mul_of_nonneg_left hh1 (Real.rpow_nonneg hq_pos.le (-(m : ℝ) / 4))
    nlinarith [Real.rpow_nonneg hG_pos.le (1 / s₁)]
  · have hqeps : (Fintype.card F : ℝ) ^ ε ≤ (G.card : ℝ) ^ (1 / s₁ - 1 / s₀) := by
      rw [show (Fintype.card F : ℝ) ^ ε =
          ((Fintype.card F : ℝ) ^ ((m : ℝ) / 4)) ^ (1 / s₁ - 1 / s₀) by
        rw [← Real.rpow_mul hq_pos.le]; rfl]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hq_pos.le _) (not_le.mp hsmall).le
        (sub_pos.mpr (one_div_lt_one_div_of_lt hs₁_pos hs₁_lt)).le
    have hres := h_eps ε hε_pos G h hzero fun x hx ↦
      ⟨(hbounds x hx).1, (hbounds x hx).2.trans (by norm_num)⟩
    calc paraboloidLpNorm 2 (ffFourier e h)
        ≤ C ε * (Fintype.card F : ℝ) ^ ε * (G.card : ℝ) ^ (1 / s₀) := hres
      _ ≤ C ε * (G.card : ℝ) ^ (1 / s₁ - 1 / s₀) * (G.card : ℝ) ^ (1 / s₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqeps hCε_nn)
            (Real.rpow_nonneg hG_pos.le _)
      _ = C ε * (G.card : ℝ) ^ (1 / s₁) := by
          rw [mul_assoc, ← Real.rpow_add hG_pos, sub_add_cancel]
      _ ≤ (2 + C ε) * (G.card : ℝ) ^ (1 / s₁) := by
          nlinarith [Real.rpow_nonneg hG_pos.le (1 / s₁)]

/-- Finite-field paraboloid epsilon-removal lemma in dimension $m + 1 \ge 2$: for a fixed finite
field $F$ of odd characteristic with primitive additive character $e$, if every function $g$ with
$\frac{1}{2} \le |g| \le 2$ on its support $G$ satisfies the restricted-type bound
$\|\widehat{g}\|_{L^2(P_{m + 1}, d\sigma)} \le C(\varepsilon)\,|F|^\varepsilon |G|^{1/s_0}$ for
every $\varepsilon > 0$, then every function $g : F^m \times F \to \mathbb{C}$ satisfies the
strong-type bound $\|\widehat{g}\|_{L^2(P_{m + 1}, d\sigma)} \le
C_{\mathrm{rem}}(s_0, s, C(\varepsilon))\,\|g\|_{L^s(F^m \times F)}$ for all
$1 \le s < \min(s_0, 2)$, with a constant independent of $|F|$. -/
theorem paraboloidLpNorm_two_ffFourier_le_of_eps_bound {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (hm : 1 ≤ m) (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {s₀ s : ℝ} (hs1 : 1 ≤ s) (hss₀ : s < s₀) (hs2 : s < 2)
    (C : ℝ → ℝ) (hC_nonneg : ∀ ε > 0, 0 ≤ C ε)
    (h_eps : ∀ ε > 0, ∀ (G : Finset ((Fin m → F) × F)) (g : (Fin m → F) × F → ℂ),
      (∀ x ∉ G, g x = 0) → (∀ x ∈ G, (1 / 2 : ℝ) ≤ ‖g x‖ ∧ ‖g x‖ ≤ 2) →
      paraboloidLpNorm 2 (ffFourier e g) ≤
        C ε * (Fintype.card F : ℝ) ^ ε * (G.card : ℝ) ^ (1 / s₀))
    (g : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      epsRemovalConst s₀ s (C (epsRemovalExponent m s₀ s)) * ffLpNorm s g := by
  classical
  set s₁ : ℝ := epsRemovalMidExponent s₀ s
  set ε : ℝ := epsRemovalExponent m s₀ s
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hs₁_gt : s < s₁ := lt_epsRemovalMidExponent hss₀ hs2
  have hs₁_pos : 0 < s₁ := hs_pos.trans hs₁_gt
  have hCε_nn : 0 ≤ C ε := hC_nonneg ε (epsRemovalExponent_pos hm hs1 hss₀ hs2)
  by_cases hg0 : g = 0
  · subst hg0
    rw [show ffFourier e (0 : (Fin m → F) × F → ℂ) = 0 by ext ξ; simp,
      paraboloidLpNorm_zero (by norm_num), ffLpNorm_zero hs_pos.ne', mul_zero]
  have hng_pos : 0 < ffLpNorm s g :=
    lt_of_le_of_ne (ffLpNorm_nonneg s g)
      (Ne.symm (mt (ffLpNorm_eq_zero_iff hs_pos g).mp hg0))
  set f : (Fin m → F) × F → ℂ := ((ffLpNorm s g)⁻¹ : ℂ) • g
  have hnf : ffLpNorm s f = 1 := by
    rw [ffLpNorm_smul hs_pos, norm_inv, Complex.norm_real, Real.norm_of_nonneg hng_pos.le,
      inv_mul_cancel₀ hng_pos.ne']
  obtain ⟨N, hdecomp⟩ := dyadic_level_decomp fun x ↦ hnf ▸ norm_le_ffLpNorm hs_pos f x
  let G : ℕ → Finset ((Fin m → F) × F) := fun k ↦
    Finset.univ.filter fun x ↦
      (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < ‖f x‖ ∧ ‖f x‖ ≤ (2 : ℝ) ^ (-(k : ℤ))
  let piece : ℕ → (Fin m → F) × F → ℂ := fun k x ↦ if x ∈ G k then f x else 0
  have hpiece_eq_decomp : f = ∑ k ∈ Finset.range N, piece k := by
    rw [hdecomp]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ext x; simp [piece, G]
  set ρ : ℝ := (2 : ℝ) ^ (-(1 - s / s₁))
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by linarith [(div_lt_one hs₁_pos).mpr hs₁_gt])
  have hterm : ∀ k : ℕ, paraboloidLpNorm 2 (ffFourier e (piece k)) ≤
      (2 + C ε) * ((2 : ℝ) ^ (s / s₁) * ρ ^ k) := fun k ↦ by
    let h : (Fin m → F) × F → ℂ := (((2 : ℝ) ^ k : ℝ) : ℂ) • piece k
    have hnorm_p : paraboloidLpNorm 2 (ffFourier e (piece k)) =
        (2 : ℝ) ^ (-(k : ℤ)) * paraboloidLpNorm 2 (ffFourier e h) := by
      have hp : piece k = (((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) • h := by
        ext x
        simp only [h, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
      rw [hp, show ffFourier e ((((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) • h) =
          (((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) • ffFourier e h by ext ξ; simp,
        paraboloidLpNorm_two_smul, Complex.norm_real,
        Real.norm_of_nonneg (zpow_nonneg (by norm_num) _)]
    have hh_b : ∀ x ∈ G k, (1 / 2 : ℝ) ≤ ‖h x‖ ∧ ‖h x‖ ≤ 1 := fun x hx ↦ by
      have hxG := (Finset.mem_filter.mp hx).2
      have hnh : ‖h x‖ = (2 : ℝ) ^ k * ‖f x‖ := by
        simp only [h, piece, hx, ↓reduceIte, Pi.smul_apply, smul_eq_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)]
      rw [hnh]
      refine ⟨?_, ?_⟩
      · have hmul : (2 : ℝ) ^ k * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = 1 / 2 := by
          rw [zpow_neg, zpow_natCast, pow_succ]; field_simp
        nlinarith [mul_lt_mul_of_pos_left hxG.1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      · calc (2 : ℝ) ^ k * ‖f x‖ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) :=
              mul_le_mul_of_nonneg_left hxG.2 (by positivity)
          _ = 1 := by rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
    have hcard_Gk : ((G k).card : ℝ) ≤ (2 : ℝ) ^ (s * ((k : ℝ) + 1)) := by
      have hlow : ((G k).card : ℝ) * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ s ≤ 1 := by
        calc ((G k).card : ℝ) * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ s
            = ∑ _x ∈ G k, ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ s := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ G k, ‖f x‖ ^ s := Finset.sum_le_sum fun x hx ↦
              Real.rpow_le_rpow (zpow_nonneg (by norm_num) _) (Finset.mem_filter.mp hx).2.1.le
                hs_pos.le
          _ ≤ ∑ x : (Fin m → F) × F, ‖f x‖ ^ s :=
              Finset.sum_le_univ_sum_of_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) s
          _ = 1 := by rw [← ffLpNorm_rpow hs_pos.ne' f, hnf, Real.one_rpow]
      have hpm :
          ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ s * (2 : ℝ) ^ (s * ((k : ℝ) + 1)) = 1 := by
        rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        have hexp : (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * s + s * ((k : ℝ) + 1)) = 0 := by
          push_cast; ring
        rw [hexp, Real.rpow_zero]
      calc ((G k).card : ℝ)
          = ((G k).card : ℝ) * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ s *
              (2 : ℝ) ^ (s * ((k : ℝ) + 1)) := by rw [mul_assoc, hpm, mul_one]
        _ ≤ 1 * (2 : ℝ) ^ (s * ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hlow (by positivity)
        _ = (2 : ℝ) ^ (s * ((k : ℝ) + 1)) := one_mul _
    have hcomb : (2 : ℝ) ^ (-(k : ℤ)) * ((G k).card : ℝ) ^ (1 / s₁) ≤
        (2 : ℝ) ^ (s / s₁) * ρ ^ k := by
      have hr : ((G k).card : ℝ) ^ (1 / s₁) ≤ (2 : ℝ) ^ (s / s₁ * ((k : ℝ) + 1)) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_Gk (by positivity)).trans_eq
          (by rw [← Real.rpow_mul (by norm_num)]; congr 1; ring)
      calc (2 : ℝ) ^ (-(k : ℤ)) * ((G k).card : ℝ) ^ (1 / s₁)
          ≤ (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (s / s₁ * ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hr (zpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (s / s₁) * ρ ^ k := by
            rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_add (by norm_num),
              show ρ ^ k = (2 : ℝ) ^ ((-(1 - s / s₁)) * (k : ℝ)) by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)],
              ← Real.rpow_add (by norm_num)]
            congr 1; push_cast; ring
    have hlev := eps_removal_level_bound hm hF he hs1 hss₀ hs2 C hC_nonneg h_eps
      (fun x hx ↦ by simp [h, piece, hx]) hh_b
    rw [hnorm_p]
    calc (2 : ℝ) ^ (-(k : ℤ)) * paraboloidLpNorm 2 (ffFourier e h)
        ≤ (2 : ℝ) ^ (-(k : ℤ)) * ((2 + C ε) * ((G k).card : ℝ) ^ (1 / s₁)) :=
          mul_le_mul_of_nonneg_left hlev (zpow_nonneg (by norm_num) _)
      _ = (2 + C ε) * ((2 : ℝ) ^ (-(k : ℤ)) * ((G k).card : ℝ) ^ (1 / s₁)) := by ring
      _ ≤ (2 + C ε) * ((2 : ℝ) ^ (s / s₁) * ρ ^ k) :=
          mul_le_mul_of_nonneg_left hcomb (by linarith)
  have hf_bound : paraboloidLpNorm 2 (ffFourier e f) ≤ epsRemovalConst s₀ s (C ε) := by
    have hff_sum : ffFourier e f = ∑ k ∈ Finset.range N, ffFourier e (piece k) := by
      ext ξ; rw [hpiece_eq_decomp, ffFourier_sum, Finset.sum_apply]
    calc paraboloidLpNorm 2 (ffFourier e f)
        ≤ ∑ k ∈ Finset.range N, paraboloidLpNorm 2 (ffFourier e (piece k)) := by
          rw [hff_sum]; exact paraboloidLpNorm_two_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, (2 + C ε) * ((2 : ℝ) ^ (s / s₁) * ρ ^ k) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (2 + C ε) * (2 : ℝ) ^ (s / s₁) * ∑ k ∈ Finset.range N, ρ ^ k := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]
      _ ≤ (2 + C ε) * (2 : ℝ) ^ (s / s₁) * (1 - ρ)⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_sum_le_inv hρ0 hρ1 N) (by positivity)
      _ = epsRemovalConst s₀ s (C ε) := by
          simp only [epsRemovalConst_def, ρ, s₁, div_eq_mul_inv]
  let c : ℂ := ((ffLpNorm s g : ℝ) : ℂ)
  have hg_eq : g = c • f := by
    ext x
    simp only [c, f, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hng_pos.ne', Complex.ofReal_one, one_mul]
  have hnorm_g : paraboloidLpNorm 2 (ffFourier e g) =
      ffLpNorm s g * paraboloidLpNorm 2 (ffFourier e f) := by
    have hff_smul : ffFourier e (c • f) = c • ffFourier e f := by
      ext ξ; exact ffFourier_smul e c f ξ
    conv_lhs => rw [hg_eq, hff_smul]
    rw [paraboloidLpNorm_two_smul]
    simp only [c, Complex.norm_real, Real.norm_of_nonneg hng_pos.le]
  rw [hnorm_g, mul_comm]
  exact mul_le_mul_of_nonneg_right hf_bound hng_pos.le

/-- Dual Fourier extension corollary of the epsilon-removal lemma: under the restricted-type
hypothesis with $q^\varepsilon$ loss at exponent $s_0$, for every pair of Hölder conjugate
exponents $r, r'$ with $1 \le r' < \min(s_0, 2)$ (equivalently $r > \max(s_0', 2)$), the
paraboloid extension operator satisfies
$\|(f\,d\sigma)^\vee\|_{L^r(F^m \times F)} \le
C_{\mathrm{rem}}(s_0, r', C(\varepsilon))\,\|f\|_{L^2(P_{m + 1}, d\sigma)}$. -/
theorem paraboloidExt_le_of_eps_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {s₀ r r' : ℝ} (hrr' : r.HolderConjugate r') (hr'1 : 1 ≤ r') (hr's₀ : r' < s₀)
    (hr'2 : r' < 2) (C : ℝ → ℝ) (hC_nonneg : ∀ ε > 0, 0 ≤ C ε)
    (h_eps : ∀ ε > 0, ∀ (G : Finset ((Fin m → F) × F)) (g : (Fin m → F) × F → ℂ),
      (∀ x ∉ G, g x = 0) → (∀ x ∈ G, (1 / 2 : ℝ) ≤ ‖g x‖ ∧ ‖g x‖ ≤ 2) →
      paraboloidLpNorm 2 (ffFourier e g) ≤
        C ε * (Fintype.card F : ℝ) ^ ε * (G.card : ℝ) ^ (1 / s₀))
    (f : (Fin m → F) × F → ℂ) :
    ffLpNorm r (paraboloidExt e f) ≤
      epsRemovalConst s₀ r' (C (epsRemovalExponent m s₀ r')) * paraboloidLpNorm 2 f := by
  have hε : 0 < epsRemovalExponent m s₀ r' := epsRemovalExponent_pos hm hr'1 hr's₀ hr'2
  have hC_pos : 0 < epsRemovalConst s₀ r' (C (epsRemovalExponent m s₀ r')) :=
    epsRemovalConst_pos hr'1 hr's₀ hr'2 (hC_nonneg _ hε)
  exact (paraboloidExt_bound_iff_ffFourier_bound e hrr' hC_pos.le).mpr
    (paraboloidLpNorm_two_ffFourier_le_of_eps_bound hm hF he hr'1 hr's₀ hr'2 C hC_nonneg h_eps) f

end EpsilonRemoval

/-! ### 3. Three-Dimensional Bilinear Mockenhaupt--Tao Decomposition -/

section BilinearMockenhauptTao

private lemma rpow_half_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)]
  nlinarith [Real.sqrt_nonneg (a + b), Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma rpow_one_fourth_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / 4 : ℝ) ≤ a ^ (1 / 4 : ℝ) + b ^ (1 / 4 : ℝ) := by
  have h14 : (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
  rw [h14, Real.rpow_mul (add_nonneg ha hb), Real.rpow_mul ha, Real.rpow_mul hb]
  exact (Real.rpow_le_rpow (by positivity) (rpow_half_add_le ha hb) (by positivity)).trans
    (rpow_half_add_le (by positivity) (by positivity))

private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma sq_rpow_half {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma pow_four_rpow_half {x : ℝ} (hx : 0 ≤ x) : (x ^ 4) ^ (1 / 2 : ℝ) = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    show ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Convolution of the horizontal slice of $g$ at height $z \in F$ with the off-origin paraboloid
surface kernel $K$: $(g_z \otimes \delta_z) * K$. -/
noncomputable def sliceConv {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    (e : AddChar F ℂ) (g : (Fin m → F) × F → ℂ) (z : F) : (Fin m → F) × F → ℂ :=
  ffConv (sliceEmbed z (sliceAt z g)) (paraboloidKernel e)

theorem sliceConv_def {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    (e : AddChar F ℂ) (g : (Fin m → F) × F → ℂ) (z : F) :
    sliceConv e g z = ffConv (sliceEmbed z (sliceAt z g)) (paraboloidKernel e) := rfl

theorem sliceConv_apply_of_snd_eq {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) (g : (Fin m → F) × F → ℂ) (z : F)
    {x : (Fin m → F) × F} (hx : x.2 = z) :
    sliceConv e g z x = 0 :=
  ffConv_sliceEmbed_eq_zero_of_snd_eq he z (sliceAt z g) hx

theorem sliceConv_apply_of_snd_ne {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hF : ringChar F ≠ 2) (e : AddChar F ℂ) (g : (Fin m → F) × F → ℂ) (z : F)
    {x : (Fin m → F) × F} (hx : x.2 ≠ z) :
    sliceConv e g z x =
      quadGaussSum e (x.2 - z) ^ m * e (-(dotProd x.1 x.1) / (4 * (x.2 - z))) *
        paraboloidExt e (paraboloidSliceLift (sliceAt z g))
          ((2 * (x.2 - z))⁻¹ • x.1, -(4 * (x.2 - z))⁻¹) :=
  ffConv_sliceEmbed_eq_of_snd_ne hF e z (sliceAt z g) hx

theorem sum_sliceConv_eq_ffConv {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    (e : AddChar F ℂ) (g : (Fin m → F) × F → ℂ) :
    ∑ z : F, sliceConv e g z = ffConv g (paraboloidKernel e) := by
  ext x
  simp_rw [Finset.sum_apply, sliceConv_def]
  rw [← ffConv_sum_left]
  have hdecomp : ∑ z : F, sliceEmbed z (sliceAt z g) = g := by
    ext y; rw [Finset.sum_apply, sum_sliceEmbed_sliceAt]
  rw [hdecomp]

private lemma ffLpNorm_four_sq_eq_two_mul_star {α : Type*} [Fintype α] (f : α → ℂ) :
    ffLpNorm 4 f ^ 2 = ffLpNorm 2 (fun x ↦ f x * star (f x)) := by
  have h4 : ffLpNorm 4 f ^ 4 = ffLpNorm 2 (fun x ↦ f x * star (f x)) ^ 2 := by
    rw [ffLpNorm_four_pow_four, ffLpNorm_two_sq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [norm_mul, norm_star]; ring
  nlinarith [sq_nonneg (ffLpNorm 4 f), ffLpNorm_nonneg 2 (fun x ↦ f x * star (f x))]

/-- Bilinear Mockenhaupt--Tao restriction inequality in arbitrary dimension $m + 1$: for any
$g : F^m \times F \to \mathbb{C}$ supported on $G$ with $|g(x)| \le M$,
$$\|\widehat{g}\|_{L^2(P_{m + 1}, d\sigma)} \le M |G|^{1/2} + M^{1/2} |G|^{3/8}
\Bigl(\sum_{z \in F} \|F_z\|_{L^4}^2 +
\sum_{z \in F} \sum_{z' \ne z} \|F_z \overline{F_{z'}}\|_{L^2}\Bigr)^{1/4},$$
where $F_z = (g_z \otimes \delta_z) * K$. -/
theorem paraboloidLpNorm_two_ffFourier_le_bilinear {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {m : ℕ} (e : AddChar F ℂ) {G : Finset ((Fin m → F) × F)} {M : ℝ}
    (hM : 0 ≤ M) {g : (Fin m → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      M * (G.card : ℝ) ^ (1 / 2 : ℝ) +
        M ^ (1 / 2 : ℝ) * (G.card : ℝ) ^ (3 / 8 : ℝ) *
          ((∑ z : F, ffLpNorm 4 (sliceConv e g z) ^ 2) +
            ∑ z : F, ∑ z' ∈ Finset.univ.erase z,
              ffLpNorm 2 (fun x ↦ sliceConv e g z x * star (sliceConv e g z' x))) ^
            (1 / 4 : ℝ) := by
  have h43 : ((4 / 3 : ℝ)).HolderConjugate 4 := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have hg2 : ffLpNorm 2 g ≤ M * (G.card : ℝ) ^ (1 / 2 : ℝ) :=
    ffLpNorm_le_of_support_bound (by norm_num) hM hg
  have hg43 : ffLpNorm (4 / 3) g ≤ M * (G.card : ℝ) ^ (3 / 4 : ℝ) := by
    simpa [show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num] using
      ffLpNorm_le_of_support_bound (r := 4 / 3) (by norm_num) hM hg
  set h := ffConv g (paraboloidKernel e)
  set S : ℝ := (∑ z : F, ffLpNorm 4 (sliceConv e g z) ^ 2) +
    ∑ z : F, ∑ z' ∈ Finset.univ.erase z,
      ffLpNorm 2 (fun x ↦ sliceConv e g z x * star (sliceConv e g z' x))
  have hS_nn : 0 ≤ S := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ffLpNorm_nonneg _ _)
  have hh_bound : ffLpNorm 4 h ^ 2 ≤ S := by
    rw [ffLpNorm_four_sq_eq_two_mul_star]
    have hprod : (fun x ↦ h x * star (h x)) =
        ∑ z : F, ∑ z' : F, fun x ↦ sliceConv e g z x * star (sliceConv e g z' x) := by
      ext x
      have hx : h x = ∑ z : F, sliceConv e g z x := by
        rw [← Finset.sum_apply, sum_sliceConv_eq_ffConv]
      simp only [Finset.sum_apply, hx, star_sum]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [hprod]
    calc ffLpNorm 2 (∑ z : F, ∑ z' : F, fun x ↦ sliceConv e g z x * star (sliceConv e g z' x))
        ≤ ∑ z : F, ffLpNorm 2
            (∑ z' : F, fun x ↦ sliceConv e g z x * star (sliceConv e g z' x)) :=
          ffLpNorm_sum_le (by norm_num) _ _
      _ ≤ ∑ z : F, ∑ z' : F,
            ffLpNorm 2 (fun x ↦ sliceConv e g z x * star (sliceConv e g z' x)) :=
          Finset.sum_le_sum fun z _ ↦ ffLpNorm_sum_le (by norm_num) _ _
      _ = ∑ z : F, (ffLpNorm 2 (fun x ↦ sliceConv e g z x * star (sliceConv e g z x)) +
            ∑ z' ∈ Finset.univ.erase z,
              ffLpNorm 2 (fun x ↦ sliceConv e g z x * star (sliceConv e g z' x))) :=
          Finset.sum_congr rfl fun z _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ z)).symm
      _ = S := by
          rw [Finset.sum_add_distrib]
          simp_rw [← ffLpNorm_four_sq_eq_two_mul_star]
          rfl
  have hh_le : ffLpNorm 4 h ≤ S ^ (1 / 2 : ℝ) := by
    have hsq : ffLpNorm 4 h ^ 2 ≤ (S ^ (1 / 2 : ℝ)) ^ 2 := by
      rwa [← Real.rpow_two (S ^ (1 / 2 : ℝ)), ← Real.rpow_mul hS_nn,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
    nlinarith [ffLpNorm_nonneg 4 h, Real.rpow_nonneg hS_nn (1 / 2 : ℝ)]
  have hsq_main : paraboloidLpNorm 2 (ffFourier e g) ^ 2 ≤
      (M * (G.card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 +
        M * (G.card : ℝ) ^ (3 / 4 : ℝ) * S ^ (1 / 2 : ℝ) := by
    rw [paraboloidLpNorm_two_sq_eq_add_conv_paraboloidKernel, ← ffLpNorm_two_sq]
    have h1 := pow_le_pow_left₀ (ffLpNorm_nonneg 2 g) hg2 2
    have h2 : (∑ x : (Fin m → F) × F, g x * star (h x)).re ≤
        M * (G.card : ℝ) ^ (3 / 4 : ℝ) * S ^ (1 / 2 : ℝ) :=
      (Complex.re_le_norm _).trans <| (norm_sum_mul_star_le_ffLpNorm h43 g h).trans <|
        mul_le_mul hg43 hh_le (ffLpNorm_nonneg 4 h) (by positivity)
    linarith
  have hrhs2 : (M * (G.card : ℝ) ^ (3 / 4 : ℝ) * S ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) =
      M ^ (1 / 2 : ℝ) * (G.card : ℝ) ^ (3 / 8 : ℝ) * S ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hM (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul hS_nn]; norm_num
  rw [← sq_rpow_half (paraboloidLpNorm_nonneg 2 (ffFourier e g)),
    ← sq_rpow_half (by positivity : 0 ≤ M * (G.card : ℝ) ^ (1 / 2 : ℝ)), ← hrhs2]
  exact (Real.rpow_le_rpow (sq_nonneg _) hsq_main (by positivity)).trans
    (rpow_half_add_le (sq_nonneg _) (by positivity))

/-- Additive energy of the paraboloid lift of a planar subset $A \subseteq F^2$ is bounded above by
the planar rectangle count $\mathcal{R}(A)$ over any field of odd characteristic. -/
theorem addEnergy_image_paraboloidLift_le_rectangleCount {F : Type*} [Field F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (A : Finset (Fin 2 → F)) :
    Finset.addEnergy (A.image paraboloidLift) (A.image paraboloidLift) ≤
      rectangleCount (A.map (fin2EquivProd F).toEmbedding) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  rw [Finset.addEnergy_eq_card_filter, rectangleCount_def]
  refine Finset.card_le_card_of_injOn
    (fun q ↦ (fin2EquivProd F q.1.1.1, fin2EquivProd F q.2.1.1,
      fin2EquivProd F q.1.2.1, fin2EquivProd F q.2.2.1)) ?_ ?_
  · rintro ⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq
    rcases hq with
      ⟨⟨⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, rfl⟩⟩, ⟨⟨u₃, hu₃, rfl⟩, ⟨u₄, hu₄, rfl⟩⟩⟩, hsum⟩
    have hfst : u₁ + u₂ = u₃ + u₄ := congrArg Prod.fst hsum
    have hsnd : dotProd u₁ u₁ + dotProd u₂ u₂ = dotProd u₃ u₃ + dotProd u₄ u₄ :=
      congrArg Prod.snd hsum
    have hu4 : u₄ = u₁ + u₂ - u₃ := by
      simpa using (congrArg (· - u₃) hfst.symm)
    have hperp : dotProd (u₁ - u₃) (u₂ - u₃) = 0 := by
      have hexp : dotProd (u₁ + u₂ - u₃) (u₁ + u₂ - u₃) =
          dotProd u₁ u₁ + dotProd u₂ u₂ - dotProd u₃ u₃ +
            2 * dotProd (u₁ - u₃) (u₂ - u₃) := by
        simp only [dotProd_sub_left, dotProd_sub_right, dotProd_add_left, dotProd_add_right]
        rw [dotProd_comm u₂ u₁, dotProd_comm u₃ u₁, dotProd_comm u₃ u₂]; ring
      rw [hu4, hexp] at hsnd
      exact (mul_eq_zero.mp (by linear_combination -hsnd : (2 : F) * _ = 0)).resolve_left h2
    have hdiff1 : u₄ - u₂ = u₁ - u₃ := by rw [hu4]; abel
    have hdiff2 : u₁ - u₄ = -(u₂ - u₃) := by rw [hu4]; abel
    refine Finset.mem_coe.mpr (mem_rectangleFinset_iff.mpr ⟨Finset.mem_map_of_mem _ hu₁,
      Finset.mem_map_of_mem _ hu₃, Finset.mem_map_of_mem _ hu₂, Finset.mem_map_of_mem _ hu₄,
      ?_, ?_, ?_, ?_⟩) <;>
    · simp only [paraboloidLift_fst, isCorner_iff, ← fin2EquivProd_sub, ← dotProd_eq_dotProd2,
        hdiff1, hdiff2, show u₃ - u₁ = -(u₁ - u₃) by abel, dotProd_neg_left, dotProd_neg_right,
        hperp, dotProd_comm (u₂ - u₃) (u₁ - u₃), neg_zero]
  · rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ hq₁ ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ hq₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image] at hq₁ hq₂
    rcases hq₁ with
      ⟨⟨⟨⟨u₁, _, rfl⟩, ⟨u₂, _, rfl⟩⟩, ⟨⟨u₃, _, rfl⟩, ⟨u₄, _, rfl⟩⟩⟩, _⟩
    rcases hq₂ with
      ⟨⟨⟨⟨v₁, _, rfl⟩, ⟨v₂, _, rfl⟩⟩, ⟨⟨v₃, _, rfl⟩, ⟨v₄, _, rfl⟩⟩⟩, _⟩
    simp only [paraboloidLift_fst, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Linear slice rectangle bound in dimension $3$: over a finite field of odd characteristic, for
$g : F^2 \times F \to \mathbb{C}$ supported on $G$ with $|g(x)| \le M$ and planar slice support
$G_z \subseteq F \times F$,
$\|(g_z \otimes \delta_z) * K\|_{L^4}^4 \le M^4 |F|^{-1} \mathcal{R}(G_z)$. -/
theorem ffLpNorm_four_sliceConv_pow_four_le_rectangleCount {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) (z : F) :
    ffLpNorm 4 (sliceConv e g z) ^ 4 ≤
      M ^ 4 * (Fintype.card F : ℝ)⁻¹ * (rectangleCount (planarSliceSupport G z) : ℝ) := by
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hg0 : sliceConv e g z = 0 := by
      ext x
      have hse : sliceEmbed z (sliceAt z g) = 0 := by
        ext y
        have hgy : g (y.1, z) = 0 :=
          norm_eq_zero.mp (le_antisymm (by simpa using hg (y.1, z)) (norm_nonneg _))
        simp [sliceEmbed_apply, sliceAt_apply, hgy]
      rw [sliceConv_def, hse, ffConv_zero_left]; rfl
    rw [hg0, ffLpNorm_zero (by norm_num)]; simp
  let c : ℂ := ((M⁻¹ : ℝ) : ℂ)
  let h : (Fin 2 → F) × F → ℂ := c • g
  have hnorm_scale : ffLpNorm 4 (sliceConv e g z) = M * ffLpNorm 4 (sliceConv e h z) := by
    have hcs : sliceConv e g z = ((M : ℝ) : ℂ) • sliceConv e h z := by
      ext x
      have hse : sliceEmbed z (sliceAt z g) = ((M : ℝ) : ℂ) • sliceEmbed z (sliceAt z h) := by
        ext y
        simp only [sliceEmbed_apply, sliceAt_apply, h, c, Pi.smul_apply, smul_eq_mul]
        split_ifs
        · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hM_pos.ne',
            Complex.ofReal_one, one_mul]
        · simp
      rw [sliceConv_def, sliceConv_def, hse, ffConv_smul_left]; rfl
    rw [hcs, ffLpNorm_smul (by norm_num), Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
  let E : Finset ((Fin 2 → F) × F) := (sliceSupport G z).image paraboloidLift
  let ϕ : (Fin 2 → F) × F → ℂ :=
    fun ξ ↦ if ξ ∈ E then paraboloidSliceLift (sliceAt z h) ξ else 0
  have hE_sub : E ⊆ paraboloid F 2 := fun ξ hξ ↦ by
    rcases Finset.mem_image.mp hξ with ⟨u, _, rfl⟩; exact paraboloidLift_mem_paraboloid u
  have hϕ_bound : ∀ ξ, ‖ϕ ξ‖ ≤ if ξ ∈ E then (1 : ℝ) else 0 := fun ξ ↦ by
    by_cases hξ : ξ ∈ E
    · simp only [ϕ, hξ, ↓reduceIte, paraboloidSliceLift_apply, sliceAt_apply]
      rcases Finset.mem_image.mp hξ with ⟨u, hu, rfl⟩
      simp only [paraboloidLift_fst, h, c, Pi.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
      have hgu : ‖g (u, z)‖ ≤ M := by simpa [mem_sliceSupport_iff.mp hu] using hg (u, z)
      exact (mul_le_mul_of_nonneg_left hgu (by positivity)).trans_eq (inv_mul_cancel₀ hM_pos.ne')
    · simp [ϕ, hξ]
  have hext_eq : paraboloidExt e (paraboloidSliceLift (sliceAt z h)) = paraboloidExt e ϕ := by
    ext x
    refine paraboloidExt_congr_on_paraboloid e (fun ξ hξ ↦ ?_) x
    by_cases hξE : ξ ∈ E
    · simp [ϕ, hξE]
    · simp only [ϕ, hξE, ↓reduceIte, paraboloidSliceLift_apply, sliceAt_apply]
      have hnot : (ξ.1, z) ∉ G := fun hmem ↦ hξE (Finset.mem_image.mpr ⟨ξ.1,
        mem_sliceSupport_iff.mpr hmem, Prod.ext rfl (mem_paraboloid_iff.mp hξ).symm⟩)
      have hg0 : g (ξ.1, z) = 0 :=
        norm_eq_zero.mp (le_antisymm (by simpa [hnot] using hg (ξ.1, z)) (norm_nonneg _))
      simp [h, hg0]
  have hslice_le := ffLpNorm_four_ffConv_sliceEmbed_le (m := 2) hF he z (sliceAt z h)
  have henergy_le := ffLpNorm_four_paraboloidExt_le_addEnergy (m := 2) he hE_sub hϕ_bound
  rw [← sliceConv_def, hext_eq] at hslice_le
  have hh4 : ffLpNorm 4 (sliceConv e h z) ≤
      (Fintype.card F : ℝ) ^ (-1 / 4 : ℝ) * (Finset.addEnergy E E : ℝ) ^ (1 / 4 : ℝ) :=
    (hslice_le.trans (mul_le_mul_of_nonneg_left henergy_le (by positivity))).trans_eq <| by
      rw [← mul_assoc, ← Real.rpow_add hq_pos]; congr 2; norm_num
  have h4_le : ffLpNorm 4 (sliceConv e h z) ^ 4 ≤
      (Fintype.card F : ℝ)⁻¹ * (Finset.addEnergy E E : ℝ) := by
    refine (pow_le_pow_left₀ (ffLpNorm_nonneg 4 _) hh4 4).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((Fintype.card F : ℝ) ^ _) 4, ← Real.rpow_mul hq_pos.le,
      ← Real.rpow_natCast ((Finset.addEnergy E E : ℝ) ^ _) 4,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num [Real.rpow_neg_one]
  rw [hnorm_scale, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h4_le.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (addEnergy_image_paraboloidLift_le_rectangleCount hF (sliceSupport G z)))
    (by positivity))) (by positivity)

private lemma norm_sliceConv_sq_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {M : ℝ} {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) {z s : F} (hsz : s ≠ z)
    (u : Fin 2 → F) :
    ‖sliceConv e g z (u, s)‖ ^ 2 =
      (Fintype.card F : ℝ)⁻¹ ^ 2 *
        ‖∑ a ∈ sliceSupport G z,
          (g (a, z) * e (-(4 * (s - z))⁻¹ * dotProd a a)) *
            e (dotProd u ((2 * (s - z))⁻¹ • a))‖ ^ 2 := by
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [sliceConv_apply_of_snd_ne hF e g z (by simpa using hsz), paraboloidExt_eq_sum_univ]
  have hsum :
      ∑ a : Fin 2 → F, paraboloidSliceLift (sliceAt z g) (paraboloidLift a) *
          e (dotProdExt ((2 * (s - z))⁻¹ • u, -(4 * (s - z))⁻¹) (paraboloidLift a)) =
        ∑ a ∈ sliceSupport G z,
          (g (a, z) * e (-(4 * (s - z))⁻¹ * dotProd a a)) *
            e (dotProd u ((2 * (s - z))⁻¹ • a)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (sliceSupport G z))]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [paraboloidSliceLift_paraboloidLift, sliceAt_apply, paraboloidLift_def, dotProdExt_mk,
        dotProd_smul_left, ← dotProd_smul_right, e.map_add_eq_mul]; ring
    · intro a _ ha
      have hg0 : g (a, z) = 0 := norm_eq_zero.mp (le_antisymm
        (by simpa [mem_sliceSupport_iff.not.mp ha] using hg (a, z)) (norm_nonneg _))
      rw [paraboloidSliceLift_paraboloidLift, sliceAt_apply, hg0, zero_mul]
  rw [hsum, norm_mul, norm_mul, norm_mul, norm_pow,
    norm_quadGaussSum_eq_sqrt_card hF he (sub_ne_zero.mpr hsz), Real.sq_sqrt hq_pos.le,
    norm_addChar_eq_one, mul_one, norm_zpow, Complex.norm_natCast, zpow_neg, zpow_natCast,
    mul_pow, mul_pow]
  field_simp [hq_pos.ne']

private lemma sum_mul_sum_product {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → ℂ) (g : β → ℂ) :
    (∑ i ∈ s, f i) * (∑ j ∈ t, g j) = ∑ p ∈ s ×ˢ t, f p.1 * g p.2 := by
  rw [Finset.sum_product, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _

private lemma sum_sliceConv_mul_sq_at_height_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) {z z' s : F}
    (hsz : s ≠ z) (hsz' : s ≠ z') :
    ∑ u : Fin 2 → F, ‖sliceConv e g z (u, s) * star (sliceConv e g z' (u, s))‖ ^ 2 ≤
      M ^ 4 * (Fintype.card F : ℝ)⁻¹ ^ 2 *
        ((((sliceSupport G z ×ˢ sliceSupport G z) ×ˢ
          (sliceSupport G z' ×ˢ sliceSupport G z')).filter
            fun q ↦ q.1.1 - q.1.2 = (-(s - z) / (s - z')) • (q.2.1 - q.2.2)).card : ℝ) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have ht1 : s - z ≠ 0 := sub_ne_zero.mpr hsz
  have ht2 : s - z' ≠ 0 := sub_ne_zero.mpr hsz'
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  set A := sliceSupport G z; set B := sliceSupport G z'
  let w₁ : (Fin 2 → F) → ℂ := fun a ↦ g (a, z) * e (-(4 * (s - z))⁻¹ * dotProd a a)
  let w₂ : (Fin 2 → F) → ℂ := fun b ↦ g (b, z') * e (-(4 * (s - z'))⁻¹ * dotProd b b)
  let S₁ : (Fin 2 → F) → ℂ := fun u ↦
    ∑ a ∈ A, w₁ a * e (dotProd u ((2 * (s - z))⁻¹ • a))
  let S₂ : (Fin 2 → F) → ℂ := fun u ↦
    ∑ b ∈ B, w₂ b * e (dotProd u ((2 * (s - z'))⁻¹ • b))
  let Q := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter
    fun q ↦ q.1.1 - q.1.2 = (-(s - z) / (s - z')) • (q.2.1 - q.2.2)
  have hfreq_iff : ∀ q : ((Fin 2 → F) × (Fin 2 → F)) × ((Fin 2 → F) × (Fin 2 → F)),
      (2 * (s - z))⁻¹ • (q.1.1 - q.1.2) + (2 * (s - z'))⁻¹ • (q.2.1 - q.2.2) = 0 ↔
        q.1.1 - q.1.2 = (-(s - z) / (s - z')) • (q.2.1 - q.2.2) := fun q ↦ by
    refine ⟨fun h0 ↦ funext fun i ↦ ?_, fun heq ↦ funext fun i ↦ ?_⟩
    · have hi := congrFun h0 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      have hmul := congrArg ((2 * (s - z)) * ·) hi
      field_simp [h2, ht1, ht2] at hmul ⊢; linear_combination hmul
    · have hi := congrFun heq i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      rw [hi]; field_simp [h2, ht1, ht2]; ring
  have hC_sum :
      ((∑ u : Fin 2 → F, ‖S₁ u‖ ^ 2 * ‖S₂ u‖ ^ 2 : ℝ) : ℂ) =
        (Fintype.card F : ℂ) ^ 2 *
          ∑ q ∈ Q, w₁ q.1.1 * star (w₁ q.1.2) * w₂ q.2.1 * star (w₂ q.2.2) := by
    have hexp_u : ∀ u : Fin 2 → F,
        ((‖S₁ u‖ ^ 2 * ‖S₂ u‖ ^ 2 : ℝ) : ℂ) =
          ∑ q ∈ (A ×ˢ A) ×ˢ (B ×ˢ B),
            (w₁ q.1.1 * star (w₁ q.1.2) * w₂ q.2.1 * star (w₂ q.2.2)) *
              e (dotProd u ((2 * (s - z))⁻¹ • (q.1.1 - q.1.2) +
                (2 * (s - z'))⁻¹ • (q.2.1 - q.2.2))) := fun u ↦ by
      rw [Complex.ofReal_mul, ofReal_norm_sq, ofReal_norm_sq]
      simp only [S₁, S₂, star_sum, star_mul', star_addChar_eq_neg]
      rw [sum_mul_sum_product, sum_mul_sum_product, sum_mul_sum_product]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have harg :
          dotProd u ((2 * (s - z))⁻¹ • q.1.1) + -(dotProd u ((2 * (s - z))⁻¹ • q.1.2)) +
            (dotProd u ((2 * (s - z'))⁻¹ • q.2.1) +
              -(dotProd u ((2 * (s - z'))⁻¹ • q.2.2))) =
          dotProd u ((2 * (s - z))⁻¹ • (q.1.1 - q.1.2) +
            (2 * (s - z'))⁻¹ • (q.2.1 - q.2.2)) := by
        simp only [dotProd_add_right, dotProd_smul_right, dotProd_sub_right]; ring
      rw [← harg, e.map_add_eq_mul, e.map_add_eq_mul, e.map_add_eq_mul]; ring
    rw [Complex.ofReal_sum]; simp_rw [hexp_u]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum, sum_addChar_dotProd_eq_ite he]
    by_cases hq : q.1.1 - q.1.2 = (-(s - z) / (s - z')) • (q.2.1 - q.2.2)
    · have hq' := (hfreq_iff q).mpr hq
      simp only [hq', ↓reduceIte]; simp only [hq, ↓reduceIte]; ring
    · have hq' := (hfreq_iff q).not.mpr hq
      simp only [hq', ↓reduceIte]; simp only [hq, ↓reduceIte, mul_zero]
  have hS_bound : ∑ u : Fin 2 → F, ‖S₁ u‖ ^ 2 * ‖S₂ u‖ ^ 2 ≤
      (Fintype.card F : ℝ) ^ 2 * (M ^ 4 * (Q.card : ℝ)) := by
    have hreal : ∑ u : Fin 2 → F, ‖S₁ u‖ ^ 2 * ‖S₂ u‖ ^ 2 =
        ‖((∑ u : Fin 2 → F, ‖S₁ u‖ ^ 2 * ‖S₂ u‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    rw [hreal, hC_sum, norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (sq_nonneg _)
    calc ∑ q ∈ Q, ‖w₁ q.1.1 * star (w₁ q.1.2) * w₂ q.2.1 * star (w₂ q.2.2)‖
        ≤ ∑ _q ∈ Q, M ^ 4 := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hq).1 with ⟨hA, hB⟩
          have hw1 : ∀ a ∈ A, ‖w₁ a‖ ≤ M := fun a ha ↦ by
            simp only [w₁, norm_mul, norm_addChar_eq_one, mul_one]
            simpa [mem_sliceSupport_iff.mp ha] using hg (a, z)
          have hw2 : ∀ b ∈ B, ‖w₂ b‖ ≤ M := fun b hb ↦ by
            simp only [w₂, norm_mul, norm_addChar_eq_one, mul_one]
            simpa [mem_sliceSupport_iff.mp hb] using hg (b, z')
          rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]
          have h12 := mul_le_mul (hw1 _ (Finset.mem_product.mp hA).1)
            (hw1 _ (Finset.mem_product.mp hA).2) (norm_nonneg _) hM
          have h34 := mul_le_mul (hw2 _ (Finset.mem_product.mp hB).1)
            (hw2 _ (Finset.mem_product.mp hB).2) (norm_nonneg _) hM
          calc ‖w₁ q.1.1‖ * ‖w₁ q.1.2‖ * ‖w₂ q.2.1‖ * ‖w₂ q.2.2‖
              = (‖w₁ q.1.1‖ * ‖w₁ q.1.2‖) * (‖w₂ q.2.1‖ * ‖w₂ q.2.2‖) := by ring
            _ ≤ (M * M) * (M * M) := mul_le_mul h12 h34 (by positivity) (by positivity)
            _ = M ^ 4 := by ring
      _ = M ^ 4 * (Q.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc ∑ u : Fin 2 → F, ‖sliceConv e g z (u, s) * star (sliceConv e g z' (u, s))‖ ^ 2
      = (Fintype.card F : ℝ)⁻¹ ^ 4 * ∑ u : Fin 2 → F, ‖S₁ u‖ ^ 2 * ‖S₂ u‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [norm_mul, norm_star, mul_pow, norm_sliceConv_sq_eq hF he hg hsz u,
          norm_sliceConv_sq_eq hF he hg hsz' u]; ring
    _ ≤ (Fintype.card F : ℝ)⁻¹ ^ 4 *
          ((Fintype.card F : ℝ) ^ 2 * (M ^ 4 * (Q.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hS_bound (by positivity)
    _ = M ^ 4 * (Fintype.card F : ℝ)⁻¹ ^ 2 * (Q.card : ℝ) := by field_simp [hq_pos.ne']

/-- Bilinear slice trapezoid bound in dimension $3$: over a finite field of odd characteristic, for
distinct heights $z \ne z'$, $g : F^2 \times F \to \mathbb{C}$ supported on $G$ with $|g(x)| \le M$,
and planar slice supports $G_z, G_{z'} \subseteq F \times F$,
$$\|F_z \overline{F_{z'}}\|_{L^2}^2 \le M^4 |F|^{-1} |G_z|\,|G_{z'}| +
M^4 |F|^{-2} \mathcal{T}(G_z, G_{z'}).$$ -/
theorem ffLpNorm_two_sliceConv_mul_sq_le_trapezoidCount {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) {z z' : F} (hzz' : z ≠ z') :
    ffLpNorm 2 (fun x ↦ sliceConv e g z x * star (sliceConv e g z' x)) ^ 2 ≤
      M ^ 4 * (Fintype.card F : ℝ)⁻¹ * ((planarSliceSupport G z).card : ℝ) *
        ((planarSliceSupport G z').card : ℝ) +
        M ^ 4 * (Fintype.card F : ℝ)⁻¹ ^ 2 *
          (trapezoidCount (planarSliceSupport G z) (planarSliceSupport G z') : ℝ) := by
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  set A := sliceSupport G z; set B := sliceSupport G z'
  set S : Finset F := (Finset.univ.erase z).erase z'
  let lam : F → F := fun s ↦ -(s - z) / (s - z')
  let Q : F → Finset (((Fin 2 → F) × (Fin 2 → F)) × ((Fin 2 → F) × (Fin 2 → F))) :=
    fun s ↦
      ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter fun q ↦ q.1.1 - q.1.2 = lam s • (q.2.1 - q.2.2)
  have hQ_total : ∑ s ∈ S, (Q s).card ≤
      Fintype.card F * (A.card * B.card) +
        trapezoidCount (planarSliceSupport G z) (planarSliceSupport G z') := by
    have hsplit : ∑ s ∈ S, (Q s).card =
        (∑ s ∈ S, ((Q s).filter fun q ↦ q.1.1 = q.1.2).card) +
          ∑ s ∈ S, ((Q s).filter fun q ↦ q.1.1 ≠ q.1.2).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ (Finset.card_filter_add_card_filter_not _).symm
    rw [hsplit]
    refine Nat.add_le_add ?_ ?_
    · have hdeg :
          ∀ s ∈ S, ((Q s).filter fun q ↦ q.1.1 = q.1.2).card ≤ A.card * B.card := by
        intro s hs
        have hlam : lam s ≠ 0 := div_ne_zero
          (neg_ne_zero.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1))
          (sub_ne_zero.mpr (Finset.mem_erase.mp hs).1)
        rw [← Finset.card_product]
        refine Finset.card_le_card_of_injOn (fun q ↦ (q.1.1, q.2.1))
          (fun q hq ↦ by
            simp only [Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
            exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hq.1.1.1.1, hq.1.1.2.1⟩))
          (fun q₁ hq₁ q₂ hq₂ heq ↦ by
            simp only [Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
            have hb1 : q₁.2.1 = q₁.2.2 := sub_eq_zero.mp ((smul_eq_zero.mp
              (by rw [← hq₁.1.2, hq₁.2, sub_self])).resolve_left hlam)
            have hb2 : q₂.2.1 = q₂.2.2 := sub_eq_zero.mp ((smul_eq_zero.mp
              (by rw [← hq₂.1.2, hq₂.2, sub_self])).resolve_left hlam)
            rcases Prod.mk.inj heq with ⟨ha, hb⟩
            exact Prod.ext (Prod.ext ha (by rw [← hq₁.2, ← hq₂.2, ha]))
              (Prod.ext hb (by rw [← hb1, ← hb2, hb])))
      exact (Finset.sum_le_sum hdeg).trans <| by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by simpa [Finset.card_univ] using Finset.card_le_univ S)
    · rw [← Finset.card_sigma, trapezoidCount_def]
      refine Finset.card_le_card_of_injOn
        (fun p ↦ (fin2EquivProd F p.2.1.1, fin2EquivProd F p.2.1.2,
          fin2EquivProd F p.2.2.1, fin2EquivProd F p.2.2.2)) ?_ ?_
      · intro p hp
        simp only [Q, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_product] at hp
        rcases hp with ⟨hs, ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, heq⟩, hneA⟩
        have hlam : lam p.1 ≠ 0 := div_ne_zero
          (neg_ne_zero.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1))
          (sub_ne_zero.mpr (Finset.mem_erase.mp hs).1)
        have hneB : p.2.2.1 ≠ p.2.2.2 := fun hb ↦
          hneA (sub_eq_zero.mp (by rw [heq, hb, sub_self, smul_zero]))
        refine Finset.mem_coe.mpr (mem_trapezoidFinset_iff.mpr
          ⟨Finset.mem_map_of_mem _ ha1, Finset.mem_map_of_mem _ ha2,
            Finset.mem_map_of_mem _ hb1, Finset.mem_map_of_mem _ hb2,
            (fin2EquivProd F).injective.ne hneA, (fin2EquivProd F).injective.ne hneB,
            lam p.1, hlam, ?_⟩)
        rw [← fin2EquivProd_sub, ← fin2EquivProd_sub, ← fin2EquivProd_smul, heq]
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Q, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_product] at hp₁ hp₂
        simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at heq
        rcases heq with ⟨h1, h2', h3, h4⟩
        have hq_eq : p₁.2 = p₂.2 := Prod.ext (Prod.ext h1 h2') (Prod.ext h3 h4)
        have hlam_eq : lam p₁.1 = lam p₂.1 := by
          have hsub : (lam p₁.1 - lam p₂.1) • (p₁.2.2.1 - p₁.2.2.2) = 0 := by
            rw [sub_smul, ← hp₁.2.1.2, hq_eq, ← hp₂.2.1.2, sub_self]
          have hneB : p₁.2.2.1 - p₁.2.2.2 ≠ 0 := fun hb ↦
            hp₁.2.2 (sub_eq_zero.mp (by rw [hp₁.2.1.2, hb, smul_zero]))
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hneB)
        have hs1z' : p₁.1 - z' ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hp₁.1).1
        have hs2z' : p₂.1 - z' ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hp₂.1).1
        have hs_eq : p₁.1 = p₂.1 := by
          simp only [lam] at hlam_eq
          field_simp [hs1z', hs2z'] at hlam_eq
          have hfac : (p₁.1 - p₂.1) * (z - z') = 0 := by linear_combination -hlam_eq
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hzz'))
        exact Sigma.ext hs_eq (heq_of_eq hq_eq)
  have hS_sum_eq :
      ffLpNorm 2 (fun x ↦ sliceConv e g z x * star (sliceConv e g z' x)) ^ 2 =
        ∑ s ∈ S, ∑ u : Fin 2 → F,
          ‖sliceConv e g z (u, s) * star (sliceConv e g z' (u, s))‖ ^ 2 := by
    rw [ffLpNorm_two_sq, Fintype.sum_prod_type_right]
    refine (Finset.sum_subset (Finset.subset_univ S) fun s _ hs ↦ ?_).symm
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hcase : s = z' ∨ s = z := by
      by_contra hnot; push Not at hnot
      exact hs (Finset.mem_erase.mpr
        ⟨hnot.1, Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_univ s⟩⟩)
    rcases hcase with hsz' | hsz
    · rw [sliceConv_apply_of_snd_eq he g z' hsz']; simp
    · rw [sliceConv_apply_of_snd_eq he g z hsz]; simp
  rw [hS_sum_eq]
  calc ∑ s ∈ S, ∑ u : Fin 2 → F,
          ‖sliceConv e g z (u, s) * star (sliceConv e g z' (u, s))‖ ^ 2
      ≤ ∑ s ∈ S, M ^ 4 * (Fintype.card F : ℝ)⁻¹ ^ 2 * ((Q s).card : ℝ) :=
        Finset.sum_le_sum fun s hs ↦ sum_sliceConv_mul_sq_at_height_le hF he hM hg
          (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1 (Finset.mem_erase.mp hs).1
    _ = M ^ 4 * (Fintype.card F : ℝ)⁻¹ ^ 2 * ((∑ s ∈ S, (Q s).card : ℕ) : ℝ) := by
        rw [← Finset.mul_sum, Nat.cast_sum]
    _ ≤ M ^ 4 * (Fintype.card F : ℝ)⁻¹ ^ 2 *
          ((Fintype.card F : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) +
            (trapezoidCount (planarSliceSupport G z) (planarSliceSupport G z') : ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hQ_total) (by positivity)
    _ = M ^ 4 * (Fintype.card F : ℝ)⁻¹ * ((planarSliceSupport G z).card : ℝ) *
          ((planarSliceSupport G z').card : ℝ) +
          M ^ 4 * (Fintype.card F : ℝ)⁻¹ ^ 2 *
            (trapezoidCount (planarSliceSupport G z) (planarSliceSupport G z') : ℝ) := by
        simp only [card_planarSliceSupport, A, B]; field_simp [hq_pos.ne']

/-- Square-root form of the linear slice rectangle bound:
$\|F_z\|_{L^4}^2 \le M^2 |F|^{-1/2} \mathcal{R}(G_z)^{1/2}$. -/
theorem ffLpNorm_four_sliceConv_sq_le_rectangleCount {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) (z : F) :
    ffLpNorm 4 (sliceConv e g z) ^ 2 ≤
      M ^ 2 * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
        (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ) := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hrhs : (M ^ 4 * (Fintype.card F : ℝ)⁻¹ *
        (rectangleCount (planarSliceSupport G z) : ℝ)) ^ (1 / 2 : ℝ) =
      M ^ 2 * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
        (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
      Real.mul_rpow (by positivity) (by positivity), pow_four_rpow_half hM,
      ← Real.rpow_neg_one (Fintype.card F : ℝ), ← Real.rpow_mul hq.le]; norm_num
  rw [← pow_four_rpow_half (ffLpNorm_nonneg 4 _), ← hrhs]
  exact Real.rpow_le_rpow (by positivity)
    (ffLpNorm_four_sliceConv_pow_four_le_rectangleCount hF he hM hg z) (by positivity)

/-- Combined bilinear slice bound in terms of $\mathcal{B}(G_z, G_{z'})$: for $z \ne z'$,
$\|F_z \overline{F_{z'}}\|_{L^2}^2 \le
M^4 |F|^{-1} |G_z|\,|G_{z'}| + M^4 |F|^{-2} \mathcal{B}(G_z, G_{z'})$. -/
theorem ffLpNorm_two_sliceConv_mul_sq_le_bilinearConfigBound {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) {z z' : F} (hzz' : z ≠ z') :
    ffLpNorm 2 (fun x ↦ sliceConv e g z x * star (sliceConv e g z' x)) ^ 2 ≤
      M ^ 4 * (Fintype.card F : ℝ)⁻¹ * ((planarSliceSupport G z).card : ℝ) *
        ((planarSliceSupport G z').card : ℝ) +
        M ^ 4 * (Fintype.card F : ℝ)⁻¹ ^ 2 *
          bilinearConfigBound (planarSliceSupport G z) (planarSliceSupport G z') := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have htrap := ffLpNorm_two_sliceConv_mul_sq_le_trapezoidCount hF he hM hg hzz'
  have hcs := pow_le_pow_left₀ (ffLpNorm_nonneg _ _)
    (ffLpNorm_two_mul_star_le_ffLpNorm_four (sliceConv e g z) (sliceConv e g z')) 2
  rw [mul_pow] at hcs
  have hq_sq : (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) =
      (Fintype.card F : ℝ)⁻¹ ^ 2 * (Fintype.card F : ℝ) := by
    rw [← Real.rpow_add hq, show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, sq, mul_assoc, inv_mul_cancel₀ hq.ne', mul_one]
  have hrect_prod : ffLpNorm 4 (sliceConv e g z) ^ 2 * ffLpNorm 4 (sliceConv e g z') ^ 2 ≤
      M ^ 4 * (Fintype.card F : ℝ)⁻¹ ^ 2 *
        ((Fintype.card F : ℝ) *
          ((rectangleCount (planarSliceSupport G z) : ℝ) *
            (rectangleCount (planarSliceSupport G z') : ℝ)) ^ (1 / 2 : ℝ)) := by
    calc _ ≤ (M ^ 2 * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
              (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ)) *
            (M ^ 2 * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
              (rectangleCount (planarSliceSupport G z') : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul (ffLpNorm_four_sliceConv_sq_le_rectangleCount hF he hM hg z)
            (ffLpNorm_four_sliceConv_sq_le_rectangleCount hF he hM hg z')
            (sq_nonneg _) (by positivity)
      _ = M ^ 4 *
            ((Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ)) *
            ((rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ) *
              (rectangleCount (planarSliceSupport G z') : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [hq_sq, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
  rw [bilinearConfigBound_def, mul_min_of_nonneg _ _ (by positivity), add_min]
  exact le_min htrap ((hcs.trans hrect_prod).trans (le_add_of_nonneg_left (by positivity)))

/-- Square-root form of the combined bilinear slice bound: for $z \ne z'$,
$\|F_z \overline{F_{z'}}\|_{L^2} \le
M^2 |F|^{-1/2} |G_z|^{1/2} |G_{z'}|^{1/2} + M^2 |F|^{-1} \mathcal{B}(G_z, G_{z'})^{1/2}$. -/
theorem ffLpNorm_two_sliceConv_mul_le_bilinearConfigBound {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) {z z' : F} (hzz' : z ≠ z') :
    ffLpNorm 2 (fun x ↦ sliceConv e g z x * star (sliceConv e g z' x)) ≤
      M ^ 2 * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
        ((planarSliceSupport G z).card : ℝ) ^ (1 / 2 : ℝ) *
        ((planarSliceSupport G z').card : ℝ) ^ (1 / 2 : ℝ) +
        M ^ 2 * (Fintype.card F : ℝ)⁻¹ *
          bilinearConfigBound (planarSliceSupport G z)
            (planarSliceSupport G z') ^ (1 / 2 : ℝ) := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hB_nn := bilinearConfigBound_nonneg (planarSliceSupport G z) (planarSliceSupport G z')
  have hrhs1 : (M ^ 4 * (Fintype.card F : ℝ)⁻¹ * ((planarSliceSupport G z).card : ℝ) *
        ((planarSliceSupport G z').card : ℝ)) ^ (1 / 2 : ℝ) =
      M ^ 2 * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
        ((planarSliceSupport G z).card : ℝ) ^ (1 / 2 : ℝ) *
        ((planarSliceSupport G z').card : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
      Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
      Real.mul_rpow (by positivity) (by positivity), pow_four_rpow_half hM,
      ← Real.rpow_neg_one (Fintype.card F : ℝ), ← Real.rpow_mul hq.le]; norm_num
  have hrhs2 : (M ^ 4 * (Fintype.card F : ℝ)⁻¹ ^ 2 *
        bilinearConfigBound (planarSliceSupport G z) (planarSliceSupport G z')) ^ (1 / 2 : ℝ) =
      M ^ 2 * (Fintype.card F : ℝ)⁻¹ *
        bilinearConfigBound (planarSliceSupport G z) (planarSliceSupport G z') ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hB_nn, Real.mul_rpow (by positivity) (by positivity),
      pow_four_rpow_half hM, sq_rpow_half (inv_nonneg.mpr hq.le)]
  rw [← sq_rpow_half (ffLpNorm_nonneg 2 _), ← hrhs1, ← hrhs2]
  exact (Real.rpow_le_rpow (sq_nonneg _)
    (ffLpNorm_two_sliceConv_mul_sq_le_bilinearConfigBound hF he hM hg hzz') (by positivity)).trans
    (rpow_half_add_le (by positivity) (by positivity))

/-- Reduced three-dimensional bilinear Mockenhaupt--Tao restriction inequality: over a finite field
of odd characteristic, for $g : F^2 \times F \to \mathbb{C}$ supported on $G$ with $|g(x)| \le M$
and planar slice supports $G_z \subseteq F \times F$,
$$\|\widehat{g}\|_{L^2(P_3, d\sigma)} \le M |G|^{1/2} + M |G|^{3/8} |F|^{-1/8}
\biggl(\sum_{z \in F} \mathcal{R}(G_z)^{1/2} +
|F|^{-1/2} \sum_{z \in F} \sum_{z' \ne z} \mathcal{B}(G_z, G_{z'})^{1/2} +
|F|\,|G|\biggr)^{1/4}.$$ -/
theorem paraboloidLpNorm_two_ffFourier_le_reduced_bilinear {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      M * (G.card : ℝ) ^ (1 / 2 : ℝ) +
        M * (G.card : ℝ) ^ (3 / 8 : ℝ) * (Fintype.card F : ℝ) ^ (-1 / 8 : ℝ) *
          ((∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ)) +
            (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
              (∑ z : F, ∑ z' ∈ Finset.univ.erase z,
                bilinearConfigBound (planarSliceSupport G z)
                  (planarSliceSupport G z') ^ (1 / 2 : ℝ)) +
            (Fintype.card F : ℝ) * (G.card : ℝ)) ^ (1 / 4 : ℝ) := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hbi := paraboloidLpNorm_two_ffFourier_le_bilinear e hM hg
  have hlin : ∑ z : F, ffLpNorm 4 (sliceConv e g z) ^ 2 ≤
      M ^ 2 * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
        ∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ ↦ ffLpNorm_four_sliceConv_sq_le_rectangleCount hF he hM hg z
  have hoff_diag :
      ∑ z : F, ∑ z' ∈ Finset.univ.erase z,
          ((planarSliceSupport G z).card : ℝ) ^ (1 / 2 : ℝ) *
            ((planarSliceSupport G z').card : ℝ) ^ (1 / 2 : ℝ) ≤
        (Fintype.card F : ℝ) * (G.card : ℝ) := by
    have hhalf := sum_rpow_card_planarSliceSupport_le (r := 1 / 2) (by norm_num) (by norm_num) G
    calc _ ≤ (∑ z : F, ((planarSliceSupport G z).card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_le_sum fun z _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ ≤ ((Fintype.card F : ℝ) ^ (1 - 1 / 2 : ℝ) * (G.card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hhalf 2
      _ = (Fintype.card F : ℝ) * (G.card : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((Fintype.card F : ℝ) ^ _) 2,
            ← Real.rpow_mul hq.le, ← Real.rpow_natCast ((G.card : ℝ) ^ _) 2,
            ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hq_inv : (Fintype.card F : ℝ)⁻¹ =
      (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_add hq, show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hbil :
      ∑ z : F, ∑ z' ∈ Finset.univ.erase z,
          ffLpNorm 2 (fun x ↦ sliceConv e g z x * star (sliceConv e g z' x)) ≤
        M ^ 2 * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
          ((Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
            (∑ z : F, ∑ z' ∈ Finset.univ.erase z,
              bilinearConfigBound (planarSliceSupport G z)
                (planarSliceSupport G z') ^ (1 / 2 : ℝ)) +
            (Fintype.card F : ℝ) * (G.card : ℝ)) := by
    have hstep :
        ∑ z : F, ∑ z' ∈ Finset.univ.erase z,
            ffLpNorm 2 (fun x ↦ sliceConv e g z x * star (sliceConv e g z' x)) ≤
          ∑ z : F, ∑ z' ∈ Finset.univ.erase z,
            (M ^ 2 * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
                ((planarSliceSupport G z).card : ℝ) ^ (1 / 2 : ℝ) *
                ((planarSliceSupport G z').card : ℝ) ^ (1 / 2 : ℝ) +
              M ^ 2 * (Fintype.card F : ℝ)⁻¹ *
                bilinearConfigBound (planarSliceSupport G z)
                  (planarSliceSupport G z') ^ (1 / 2 : ℝ)) :=
      Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun z' hz' ↦
        ffLpNorm_two_sliceConv_mul_le_bilinearConfigBound hF he hM hg
          (Ne.symm (Finset.mem_erase.mp hz').1)
    simp_rw [Finset.sum_add_distrib,
      mul_assoc (M ^ 2 * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ)), ← Finset.mul_sum] at hstep
    have hoff := mul_le_mul_of_nonneg_left hoff_diag
      (by positivity : 0 ≤ M ^ 2 * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ))
    simp_rw [← Finset.mul_sum] at hoff; rw [hq_inv] at hstep; linarith
  set T : ℝ := (∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ)) +
    (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
      (∑ z : F, ∑ z' ∈ Finset.univ.erase z,
        bilinearConfigBound (planarSliceSupport G z) (planarSliceSupport G z') ^ (1 / 2 : ℝ)) +
    (Fintype.card F : ℝ) * (G.card : ℝ)
  have hT_nn : 0 ≤ T := add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (bilinearConfigBound_nonneg _ _) _))) (by positivity)
  have hrpow :
      ((∑ z : F, ffLpNorm 4 (sliceConv e g z) ^ 2) +
          ∑ z : F, ∑ z' ∈ Finset.univ.erase z,
            ffLpNorm 2 (fun x ↦ sliceConv e g z x * star (sliceConv e g z' x))) ^
          (1 / 4 : ℝ) ≤
        M ^ (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-1 / 8 : ℝ) * T ^ (1 / 4 : ℝ) := by
    have hsum_le :
        (∑ z : F, ffLpNorm 4 (sliceConv e g z) ^ 2) +
            ∑ z : F, ∑ z' ∈ Finset.univ.erase z,
              ffLpNorm 2 (fun x ↦ sliceConv e g z x * star (sliceConv e g z' x)) ≤
          M ^ 2 * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) * T :=
      (add_le_add hlin hbil).trans_eq (by dsimp only [T]; ring)
    refine (Real.rpow_le_rpow (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ffLpNorm_nonneg _ _))
      hsum_le (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hT_nn, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast M 2, ← Real.rpow_mul hM, ← Real.rpow_mul hq.le]; norm_num
  have hM_mul : M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M := by
    rw [← Real.rpow_add' hM (by norm_num)]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hrpow
    (by positivity : 0 ≤ M ^ (1 / 2 : ℝ) * (G.card : ℝ) ^ (3 / 8 : ℝ))
  refine (hbi.trans (add_le_add_right hmul _)).trans_eq ?_
  calc _ = M * (G.card : ℝ) ^ (1 / 2 : ℝ) +
          (M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) * (G.card : ℝ) ^ (3 / 8 : ℝ) *
            (Fintype.card F : ℝ) ^ (-1 / 8 : ℝ) * T ^ (1 / 4 : ℝ) := by ring
    _ = _ := by rw [hM_mul]

/-- Rectangle-sum consequence of the reduced bilinear Mockenhaupt--Tao inequality: bounding
$\mathcal{B}(G_z, G_{z'}) \le |F|\,(\mathcal{R}(G_z)\,\mathcal{R}(G_{z'}))^{1/2}$ yields
$$\|\widehat{g}\|_{L^2(P_3, d\sigma)} \le M |G|^{1/2} +
2 M |G|^{3/8} |F|^{-1/8} \Bigl(\sum_{z \in F} \mathcal{R}(G_z)^{1/4}\Bigr)^{1/2} +
M |F|^{1/8} |G|^{5/8}.$$ -/
theorem paraboloidLpNorm_two_ffFourier_le_sum_rectangleCount_rpow_one_fourth {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M)
    {g : (Fin 2 → F) × F → ℂ} (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      M * (G.card : ℝ) ^ (1 / 2 : ℝ) +
        2 * M * (G.card : ℝ) ^ (3 / 8 : ℝ) * (Fintype.card F : ℝ) ^ (-1 / 8 : ℝ) *
          (∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 4 : ℝ)) ^
            (1 / 2 : ℝ) +
        M * (Fintype.card F : ℝ) ^ (1 / 8 : ℝ) * (G.card : ℝ) ^ (5 / 8 : ℝ) := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hred := paraboloidLpNorm_two_ffFourier_le_reduced_bilinear hF he hM hg
  set S : ℝ := ∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 4 : ℝ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hdiag :
      ∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ) ≤ S ^ 2 := by
    have hterm : ∀ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ) =
        ((rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := fun z ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    simp_rw [hterm]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ by positivity
  have hoff :
      (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
          (∑ z : F, ∑ z' ∈ Finset.univ.erase z,
            bilinearConfigBound (planarSliceSupport G z)
              (planarSliceSupport G z') ^ (1 / 2 : ℝ)) ≤ S ^ 2 := by
    have hterm : ∀ z z' : F,
        bilinearConfigBound (planarSliceSupport G z) (planarSliceSupport G z') ^ (1 / 2 : ℝ) ≤
          (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) *
            ((rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 4 : ℝ) *
              (rectangleCount (planarSliceSupport G z') : ℝ) ^ (1 / 4 : ℝ)) := fun z z' ↦ by
      refine (Real.rpow_le_rpow (bilinearConfigBound_nonneg _ _)
        (bilinearConfigBound_le_mul_sqrt_rectangleCount _ _) (by positivity)).trans_eq ?_
      rw [Real.mul_rpow hq.le (by positivity),
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hsum :
        ∑ z : F, ∑ z' ∈ Finset.univ.erase z,
            bilinearConfigBound (planarSliceSupport G z)
              (planarSliceSupport G z') ^ (1 / 2 : ℝ) ≤
          (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * S ^ 2 :=
      (Finset.sum_le_sum fun z _ ↦ (Finset.sum_le_sum fun z' _ ↦ hterm z z').trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)).trans_eq
        (by simp_rw [← Finset.mul_sum]; congr 1; rw [sq, Finset.sum_mul])
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_add hq, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
      Real.rpow_zero, one_mul]
  have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow (by positivity) (by norm_num : (2 : ℝ) ≤ 2 ^ 4) (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by positivity)]; norm_num)
  have hbracket :
      ((∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ)) +
          (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
            (∑ z : F, ∑ z' ∈ Finset.univ.erase z,
              bilinearConfigBound (planarSliceSupport G z)
                (planarSliceSupport G z') ^ (1 / 2 : ℝ)) +
          (Fintype.card F : ℝ) * (G.card : ℝ)) ^ (1 / 4 : ℝ) ≤
        2 * S ^ (1 / 2 : ℝ) +
          (Fintype.card F : ℝ) ^ (1 / 4 : ℝ) * (G.card : ℝ) ^ (1 / 4 : ℝ) := by
    calc _ ≤ (2 * S ^ 2 + (Fintype.card F : ℝ) * (G.card : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              Real.rpow_nonneg (bilinearConfigBound_nonneg _ _) _))) (by positivity))
            (by linarith) (by positivity)
      _ ≤ (2 * S ^ 2) ^ (1 / 4 : ℝ) +
            ((Fintype.card F : ℝ) * (G.card : ℝ)) ^ (1 / 4 : ℝ) :=
          rpow_one_fourth_add_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * S ^ (1 / 2 : ℝ) +
            (Fintype.card F : ℝ) ^ (1 / 4 : ℝ) * (G.card : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (sq_nonneg S), ← Real.rpow_natCast S 2,
            ← Real.rpow_mul hS_nn, show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
            Real.mul_rpow hq.le (Nat.cast_nonneg _)]
      _ ≤ 2 * S ^ (1 / 2 : ℝ) +
            (Fintype.card F : ℝ) ^ (1 / 4 : ℝ) * (G.card : ℝ) ^ (1 / 4 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right h2_14 (Real.rpow_nonneg hS_nn _)) le_rfl
  have hdiag_term :
      M * (G.card : ℝ) ^ (3 / 8 : ℝ) * (Fintype.card F : ℝ) ^ (-1 / 8 : ℝ) *
          ((Fintype.card F : ℝ) ^ (1 / 4 : ℝ) * (G.card : ℝ) ^ (1 / 4 : ℝ)) =
        M * (Fintype.card F : ℝ) ^ (1 / 8 : ℝ) * (G.card : ℝ) ^ (5 / 8 : ℝ) := by
    have hq_exp : (Fintype.card F : ℝ) ^ (-1 / 8 : ℝ) * (Fintype.card F : ℝ) ^ (1 / 4 : ℝ) =
        (Fintype.card F : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hq]; norm_num
    have hG_exp : (G.card : ℝ) ^ (3 / 8 : ℝ) * (G.card : ℝ) ^ (1 / 4 : ℝ) =
        (G.card : ℝ) ^ (5 / 8 : ℝ) := by
      rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]; norm_num
    linear_combination M * (G.card : ℝ) ^ (3 / 8 : ℝ) * (G.card : ℝ) ^ (1 / 4 : ℝ) * hq_exp +
      M * (Fintype.card F : ℝ) ^ (1 / 8 : ℝ) * hG_exp
  have hmul := mul_le_mul_of_nonneg_left hbracket
    (by positivity : 0 ≤ M * (G.card : ℝ) ^ (3 / 8 : ℝ) *
      (Fintype.card F : ℝ) ^ (-1 / 8 : ℝ))
  linarith

end BilinearMockenhauptTao

/-! ### 4. Nontrivial Witnesses over `ZMod 3` -/

section Witnesses

/-- Active witness for `fin2EquivProd` and `dotProd_eq_dotProd2` on a nonzero vector in
$\mathbb{F}_3^2$. -/
theorem dotProd_fin2EquivProd_zmod3 :
    dotProd (![(1 : ZMod 3), 2]) (![(1 : ZMod 3), 2]) =
      dotProd2 (fin2EquivProd (ZMod 3) ![(1 : ZMod 3), 2])
        (fin2EquivProd (ZMod 3) ![(1 : ZMod 3), 2]) :=
  dotProd_eq_dotProd2 _ _

/-- Active witness for the epsilon-removal lemma over $\mathbb{F}_3$ with $m = 2$, $s_0 = 2$, and
$s = 3/2$ using the Parseval bound. -/
theorem paraboloidLpNorm_two_ffFourier_zmod3_eps_removal
    (g : (Fin 2 → ZMod 3) × ZMod 3 → ℂ) :
    paraboloidLpNorm 2 (ffFourier (ZMod.stdAddChar (N := 3)) g) ≤
      epsRemovalConst 2 (3 / 2) (2 * (3 : ℝ) ^ (1 / 2 : ℝ)) * ffLpNorm (3 / 2) g := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  refine paraboloidLpNorm_two_ffFourier_le_of_eps_bound (m := 2) (by norm_num) hchar
    (ZMod.isPrimitive_stdAddChar 3) (s₀ := 2) (s := 3 / 2) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ↦ 2 * (3 : ℝ) ^ (1 / 2 : ℝ)) (fun _ _ ↦ by positivity) ?_ g
  intro ε hε G h hzero hbound
  have hsupp : ∀ x, ‖h x‖ ≤ if x ∈ G then (2 : ℝ) else 0 := fun x ↦ by
    by_cases hx : x ∈ G
    · simpa [hx] using (hbound x hx).2
    · simp [hx, hzero x hx]
  have hp := paraboloidLpNorm_two_ffFourier_le (m := 2) (ZMod.isPrimitive_stdAddChar 3) h
  have hh2 : ffLpNorm 2 h ≤ 2 * (G.card : ℝ) ^ (1 / 2 : ℝ) :=
    ffLpNorm_le_of_support_bound (r := 2) (by norm_num) (by norm_num) hsupp
  have h3eps : (1 : ℝ) ≤ (3 : ℝ) ^ ε := Real.one_le_rpow (by norm_num) hε.le
  rw [ZMod.card] at hp ⊢
  calc paraboloidLpNorm 2 (ffFourier (ZMod.stdAddChar (N := 3)) h)
      ≤ (3 : ℝ) ^ (1 / 2 : ℝ) * (2 * (G.card : ℝ) ^ (1 / 2 : ℝ)) :=
        hp.trans (mul_le_mul_of_nonneg_left hh2 (by positivity))
    _ = 2 * (3 : ℝ) ^ (1 / 2 : ℝ) * 1 * (G.card : ℝ) ^ (1 / 2 : ℝ) := by ring
    _ ≤ 2 * (3 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ ε * (G.card : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3eps (by positivity)) (by positivity)

/-- Active witness for `paraboloidLpNorm_two_ffFourier_le_reduced_bilinear` over $\mathbb{F}_3$
with a nonempty support $G$. -/
theorem paraboloidLpNorm_two_ffFourier_zmod3_reduced_bilinear
    {G : Finset ((Fin 2 → ZMod 3) × ZMod 3)} {g : (Fin 2 → ZMod 3) × ZMod 3 → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then (1 : ℝ) else 0) :
    paraboloidLpNorm 2 (ffFourier (ZMod.stdAddChar (N := 3)) g) ≤
      (G.card : ℝ) ^ (1 / 2 : ℝ) +
        (G.card : ℝ) ^ (3 / 8 : ℝ) * (3 : ℝ) ^ (-1 / 8 : ℝ) *
          ((∑ z : ZMod 3, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ)) +
            (3 : ℝ) ^ (-1 / 2 : ℝ) *
              (∑ z : ZMod 3, ∑ z' ∈ Finset.univ.erase z,
                bilinearConfigBound (planarSliceSupport G z)
                  (planarSliceSupport G z') ^ (1 / 2 : ℝ)) +
            (3 : ℝ) * (G.card : ℝ)) ^ (1 / 4 : ℝ) := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  simpa [ZMod.card] using paraboloidLpNorm_two_ffFourier_le_reduced_bilinear hchar
    (ZMod.isPrimitive_stdAddChar 3) zero_le_one hg

end Witnesses

end FiniteFieldRestriction

