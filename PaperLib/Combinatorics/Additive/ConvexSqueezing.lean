module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Nested Interval Squeezing and Three-Shift Convex Expanders

This module formalizes strict monotonicity of fixed-width secant increments over arbitrary linearly
ordered fields, the Cauchy–Schwarz rank-energy cancellation inequality over linearly ordered
additive abelian groups, and the two-level nested interval-squeezing argument yielding both the
exact logarithm-free natural-number three-shift convex expander bound and its logarithmic corollary
on convex domains `D : Set ℝ` and globally on `ℝ`, all under standard Lean axioms.

## Main declarations

* `StrictConvexOn.sub_lt_sub_of_lt`, `StrictConcaveOn.sub_lt_sub_of_lt`: strict monotonicity and
  antitonicity of fixed-width secant increments `t ↦ f (t + δ) - f t` on convex subsets of any
  linearly ordered field `𝕜`.
* `Finset.forall_le_sub_orderEmbOfFin_iff`: equivalence between the consecutive sorted-gap lower
  bound `δ ≤ a_{i+1} - a_i` and the pairwise lower bound `∀ a ∈ A, ∀ b ∈ A, a < b → δ ≤ b - a`.
* `Finset.sub_one_pow_three_le_sixteen_mul_sum_rank`: pure natural-number Cauchy–Schwarz
  rank-energy cancellation `(M - 1) ^ 3 ≤ 16 * SX * SY` over any linearly ordered abelian group.
* `Finset.sub_one_pow_three_le_sixteen_mul_sum_rank_witness`: concrete active witness on
  `Fin 3 → ℤ` with colliding consecutive `x`-gaps and separated consecutive `y`-gaps.
* `Finset.card_threeShift_expander_ge_nat`, `Finset.card_threeShift_expander_ge_real`,
  `Finset.card_threeShift_expander_ge_div_log_cube`: three-shift convex expander bounds on a
  convex domain `D : Set ℝ`.
* `Finset.card_threeShift_expander_ge_nat_univ`, `Finset.card_threeShift_expander_ge_real_univ`,
  `Finset.card_threeShift_expander_ge_div_log_cube_univ`: global `ℝ` specializations.

## References

* Oliver Roche-Newton, *A lower bound for the number of pinned angles determined by a Cartesian
  product set*, arXiv:2406.06206 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### Convex Secant Shift Monotonicity -/

section SecantShift

/-- Over any linearly ordered field `𝕜`, if `f : 𝕜 → 𝕜` is strictly convex on `D`, `s < t`,
`0 < δ`, `s ∈ D`, and `t + δ ∈ D`, then the fixed-width secant increment strictly increases:
`f (s + δ) - f s < f (t + δ) - f t`. -/
theorem StrictConvexOn.sub_lt_sub_of_lt
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {D : Set 𝕜} {f : 𝕜 → 𝕜} (hf : StrictConvexOn 𝕜 D f)
    {s t δ : 𝕜} (hst : s < t) (hδ : 0 < δ) (hs : s ∈ D) (htd : t + δ ∈ D) :
    f (s + δ) - f s < f (t + δ) - f t := by
  let L : 𝕜 := t + δ - s
  have hL : 0 < L := by dsimp only [L]; linarith
  let α : 𝕜 := (t - s) / L
  let β : 𝕜 := δ / L
  have hα : 0 < α := div_pos (by linarith) hL
  have hβ : 0 < β := div_pos hδ hL
  have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [hL.ne']; dsimp only [L]; ring
  have h1 := hf.2 hs htd (by linarith) hα hβ hαβ
  have h2 := hf.2 hs htd (by linarith) hβ hα (by linarith)
  simp only [smul_eq_mul] at h1 h2
  have hc1 : α * s + β * (t + δ) = s + δ := by
    dsimp only [α, β]; field_simp [hL.ne']; dsimp only [L]; ring
  have hc2 : β * s + α * (t + δ) = t := by
    dsimp only [α, β]; field_simp [hL.ne']; dsimp only [L]; ring
  rw [hc1] at h1; rw [hc2] at h2
  have hsum : (α + β) * f s + (β + α) * f (t + δ) = f s + f (t + δ) := by
    rw [hαβ, add_comm β α, hαβ, one_mul, one_mul]
  linarith

/-- Over any linearly ordered field `𝕜`, if `f : 𝕜 → 𝕜` is strictly concave on `D`, `s < t`,
`0 < δ`, `s ∈ D`, and `t + δ ∈ D`, then the fixed-width secant increment strictly decreases:
`f (t + δ) - f t < f (s + δ) - f s`. -/
theorem StrictConcaveOn.sub_lt_sub_of_lt
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {D : Set 𝕜} {f : 𝕜 → 𝕜} (hf : StrictConcaveOn 𝕜 D f)
    {s t δ : 𝕜} (hst : s < t) (hδ : 0 < δ) (hs : s ∈ D) (htd : t + δ ∈ D) :
    f (t + δ) - f t < f (s + δ) - f s := by
  have h := hf.neg.sub_lt_sub_of_lt hst hδ hs htd
  simp only [Pi.neg_apply] at h; linarith

end SecantShift

open scoped Pointwise

namespace Finset

/-! ### Consecutive Gap Equivalence and Rank-Energy Cancellation -/

section RankEnergy

private lemma image_univ_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α) :
    Finset.univ.image (s.orderEmbOfFin rfl) = s := by
  refine Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun i _ ↦ Finset.orderEmbOfFin_mem s rfl i) ?_
  rw [Finset.card_image_of_injective _ (s.orderEmbOfFin rfl).injective, Finset.card_fin]

private lemma sum_orderEmbOfFin {α β : Type*} [LinearOrder α] [AddCommMonoid β]
    (s : Finset α) (f : α → β) :
    ∑ i : Fin #s, f (s.orderEmbOfFin rfl i) = ∑ x ∈ s, f x := by
  conv_rhs => rw [← image_univ_orderEmbOfFin s]
  exact (Finset.sum_image fun _ _ _ _ h ↦ (s.orderEmbOfFin rfl).injective h).symm

/-- In a linearly ordered additive abelian group, a lower bound `δ` on every consecutive difference
of the sorted enumeration of a finite set `A` is equivalent to `δ ≤ b - a` for all `a, b ∈ A` with
`a < b`. -/
theorem forall_le_sub_orderEmbOfFin_iff
    {α : Type*} [LinearOrder α] [AddCommGroup α] [IsOrderedAddMonoid α]
    {A : Finset α} {δ : α} :
    (∀ (i : ℕ) (hi : i + 1 < #A),
      δ ≤ A.orderEmbOfFin rfl ⟨i + 1, hi⟩ - A.orderEmbOfFin rfl ⟨i, Nat.lt_of_succ_lt hi⟩) ↔
    (∀ a ∈ A, ∀ b ∈ A, a < b → δ ≤ b - a) := by
  let e := A.orderEmbOfFin rfl
  refine ⟨fun h a ha b hb hab ↦ ?_, fun h i hi ↦ ?_⟩
  · rw [← image_univ_orderEmbOfFin A] at ha hb
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    have hij : i < j := e.lt_iff_lt.mp hab
    have hstep : δ ≤ e ⟨i.val + 1, by omega⟩ - e ⟨i.val, i.isLt⟩ := h i.val (by omega)
    have hmono : e ⟨i.val + 1, by omega⟩ ≤ e j := e.monotone (Fin.mk_le_mk.mpr (by omega))
    have htel : (e j - e ⟨i.val + 1, by omega⟩) + (e ⟨i.val + 1, by omega⟩ - e i) = e j - e i := by
      abel
    rw [← htel]
    simpa only [zero_add] using add_le_add (sub_nonneg.mpr hmono) hstep
  · exact h (e ⟨i, Nat.lt_of_succ_lt hi⟩) (Finset.orderEmbOfFin_mem A rfl _)
      (e ⟨i + 1, hi⟩) (Finset.orderEmbOfFin_mem A rfl _)
      (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))

private lemma sq_card_le_two_mul_sum_of_one_le {S : Finset ℕ} (hS : ∀ m ∈ S, 1 ≤ m) :
    #S ^ 2 ≤ 2 * ∑ m ∈ S, m := by
  let e := S.orderEmbOfFin rfl
  have hbound : ∀ (k : ℕ) (hk : k < #S), k + 1 ≤ e ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro hk; exact hS _ (Finset.orderEmbOfFin_mem S rfl _)
    | succ k ih =>
      intro hk; have hprev := ih (Nat.lt_of_succ_lt hk)
      have hlt := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k) :
        (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin #S) < ⟨k + 1, hk⟩)
      omega
  have hsum_eq : ∑ m ∈ S, m = ∑ i : Fin #S, e i := (sum_orderEmbOfFin S id).symm
  have hsum_ge : ∑ i : Fin #S, (i.val + 1) ≤ ∑ i : Fin #S, e i :=
    Finset.sum_le_sum fun i _ ↦ hbound i.val i.isLt
  have hgauss : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, (k + 1) = n * (n + 1) := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hfin_range : ∑ i : Fin #S, (i.val + 1) = ∑ k ∈ Finset.range #S, (k + 1) :=
    Fin.sum_univ_eq_sum_range (fun k ↦ k + 1) #S
  nlinarith [hgauss #S]

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    (∑ i ∈ s, g i) ^ 2 ≤ #s * ∑ i ∈ s, g i ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((g i : ℤ) - (g j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, ((g i : ℤ) - (g j : ℤ)) ^ 2) =
      2 * (#s : ℤ) * (∑ i ∈ s, (g i : ℤ) ^ 2) - 2 * (∑ i ∈ s, (g i : ℤ)) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]; ring
  have hℤ : (∑ i ∈ s, (g i : ℤ)) ^ 2 ≤ (#s : ℤ) * ∑ i ∈ s, (g i : ℤ) ^ 2 := by linarith
  exact_mod_cast hℤ

/-- **Cauchy–Schwarz rank-energy cancellation**: for any sequences `x, y : Fin M → α` in a linearly
ordered additive abelian group such that equal consecutive `x`-differences always correspond to
distinct consecutive `y`-differences, the cumulative rank sums `SX` and `SY` of consecutive gaps
inside the positive-index difference sets `DX` and `DY` satisfy `(M - 1) ^ 3 ≤ 16 * SX * SY`. -/
theorem sub_one_pow_three_le_sixteen_mul_sum_rank
    {α : Type*} [LinearOrder α] [AddCommGroup α] {M : ℕ} {x y : Fin M → α}
    (hgap : ∀ s s' : Fin (M - 1), s < s' →
      x ⟨s.val + 1, by omega⟩ - x ⟨s.val, by omega⟩ =
        x ⟨s'.val + 1, by omega⟩ - x ⟨s'.val, by omega⟩ →
      y ⟨s.val + 1, by omega⟩ - y ⟨s.val, by omega⟩ ≠
        y ⟨s'.val + 1, by omega⟩ - y ⟨s'.val, by omega⟩) :
    let DX : Finset α :=
      ((Finset.univ ×ˢ Finset.univ).filter fun ij : Fin M × Fin M ↦ ij.1 < ij.2).image
        fun ij ↦ x ij.2 - x ij.1
    let DY : Finset α :=
      ((Finset.univ ×ˢ Finset.univ).filter fun ij : Fin M × Fin M ↦ ij.1 < ij.2).image
        fun ij ↦ y ij.2 - y ij.1
    let SX : ℕ := ∑ s : Fin (M - 1),
      #(DX.filter (· ≤ x ⟨s.val + 1, by omega⟩ - x ⟨s.val, by omega⟩))
    let SY : ℕ := ∑ s : Fin (M - 1),
      #(DY.filter (· ≤ y ⟨s.val + 1, by omega⟩ - y ⟨s.val, by omega⟩))
    (M - 1) ^ 3 ≤ 16 * SX * SY := by
  intro DX DY SX SY
  rcases lt_or_ge M 2 with hM | hM
  · rw [show M - 1 = 0 by omega]; simp
  let K : ℕ := M - 1
  have hK : 1 ≤ K := by omega
  let dx : Fin K → α := fun s ↦ x ⟨s.val + 1, by omega⟩ - x ⟨s.val, by omega⟩
  let dy : Fin K → α := fun s ↦ y ⟨s.val + 1, by omega⟩ - y ⟨s.val, by omega⟩
  let rk : Finset α → α → ℕ := fun D δ ↦ #(D.filter (· ≤ δ))
  have hrk_pos : ∀ {D : Finset α} {z : α}, z ∈ D → 1 ≤ rk D z := fun hz ↦
    Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hz, le_rfl⟩⟩
  have hrk_strict : ∀ {D : Finset α}, StrictMonoOn (rk D) D := by
    intro D z₁ _ z₂ hz₂ hlt
    refine Finset.card_lt_card ⟨fun u hu ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.trans hlt.le⟩, fun hsub ↦ ?_⟩
    exact not_le_of_gt hlt (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hz₂, le_rfl⟩))).2
  have hdx_mem : ∀ s : Fin K, dx s ∈ DX := fun s ↦
    Finset.mem_image.mpr ⟨(⟨s.val, by omega⟩, ⟨s.val + 1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self s.val)⟩, rfl⟩
  have hdy_mem : ∀ s : Fin K, dy s ∈ DY := fun s ↦
    Finset.mem_image.mpr ⟨(⟨s.val, by omega⟩, ⟨s.val + 1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self s.val)⟩, rfl⟩
  let G : Finset α := Finset.univ.image dx
  let F : α → Finset (Fin K) := fun d ↦ Finset.univ.filter fun s ↦ dx s = d
  let r : α → ℕ := fun d ↦ #(F d)
  let E : ℕ := ∑ d ∈ G, r d ^ 2
  have hE_pos : 0 < E := by
    let s₀ : Fin K := ⟨0, hK⟩
    have hr₀ : 1 ≤ r (dx s₀) :=
      Finset.card_pos.mpr ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hle : r (dx s₀) ^ 2 ≤ E := Finset.single_le_sum (f := fun d ↦ r d ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_image_of_mem dx (Finset.mem_univ s₀))
    nlinarith
  have hE_le : E ≤ 2 * SY := by
    have hSY_fib : SY = ∑ d ∈ G, ∑ s ∈ F d, rk DY (dy s) :=
      (Finset.sum_fiberwise_of_maps_to (fun s _ ↦ Finset.mem_image_of_mem dx (Finset.mem_univ s))
        (fun s ↦ rk DY (dy s))).symm
    rw [hSY_fib, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hinj : Set.InjOn (fun s : Fin K ↦ rk DY (dy s)) (F d) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have hdy_eq : dy s₁ = dy s₂ := hrk_strict.injOn (hdy_mem s₁) (hdy_mem s₂) heq
      have hdx₁ : dx s₁ = d := (Finset.mem_filter.mp hs₁).2
      have hdx₂ : dx s₂ = d := (Finset.mem_filter.mp hs₂).2
      rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
      · exact False.elim (hgap s₁ s₂ hlt (hdx₁.trans hdx₂.symm) hdy_eq)
      · rfl
      · exact False.elim (hgap s₂ s₁ hgt (hdx₂.trans hdx₁.symm) hdy_eq.symm)
    let T : Finset ℕ := (F d).image (fun s ↦ rk DY (dy s))
    have hT_sum : ∑ m ∈ T, m = ∑ s ∈ F d, rk DY (dy s) := Finset.sum_image hinj
    dsimp only [r]
    rw [← Finset.card_image_of_injOn hinj, ← hT_sum]
    exact sq_card_le_two_mul_sum_of_one_le fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨s, _, rfl⟩; exact hrk_pos (hdy_mem s)
  let e := G.orderEmbOfFin rfl
  have hK_sum : ∑ k : Fin #G, r (e k) = K := by
    rw [sum_orderEmbOfFin G r]
    have hf := Finset.sum_fiberwise_of_maps_to
      (fun s (_ : s ∈ (Finset.univ : Finset (Fin K))) ↦
        Finset.mem_image_of_mem dx (Finset.mem_univ s)) (fun _ ↦ (1 : ℕ))
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin, F, r] using hf
  have hE_sum : ∑ k : Fin #G, r (e k) ^ 2 = E := sum_orderEmbOfFin G (fun d ↦ r d ^ 2)
  have hrk_ge : ∀ k : Fin #G, k.val + 1 ≤ rk DX (e k) := by
    intro k
    let lo_k := Finset.univ.filter fun j : Fin #G ↦ j ≤ k
    have hlo_card : #lo_k = k.val + 1 := by
      rw [← Finset.card_image_of_injective lo_k Fin.val_injective]
      have heq : lo_k.image Fin.val = Finset.range (k.val + 1) := by
        ext m
        simp only [lo_k, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨j, hjk, hjm⟩ ↦ by have : j.val ≤ k.val := hjk; omega,
          fun hm ↦ ⟨⟨m, by omega⟩, Fin.mk_le_mk.mpr (by omega), rfl⟩⟩
      rw [heq, Finset.card_range]
    have hsub : lo_k.image e ⊆ DX.filter (· ≤ e k) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
      have hjk : j ≤ k := (Finset.mem_filter.mp hj).2
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem G rfl j) with ⟨s, _, hs_eq⟩
      exact Finset.mem_filter.mpr ⟨hs_eq ▸ hdx_mem s, e.monotone hjk⟩
    rw [← hlo_card, ← Finset.card_image_of_injective lo_k e.injective]
    exact Finset.card_le_card hsub
  let S : ℕ := ∑ k : Fin #G, (k.val + 1) * r (e k)
  have hS_le_SX : S ≤ SX := by
    have hSX_fib : SX = ∑ d ∈ G, r d * rk DX d := by
      have hf : SX = ∑ d ∈ G, ∑ s ∈ F d, rk DX (dx s) := (Finset.sum_fiberwise_of_maps_to
        (fun s _ ↦ Finset.mem_image_of_mem dx (Finset.mem_univ s)) (fun s ↦ rk DX (dx s))).symm
      refine hf.trans (Finset.sum_congr rfl fun d _ ↦ ?_)
      have hcongr : ∑ s ∈ F d, rk DX (dx s) = ∑ _s ∈ F d, rk DX d :=
        Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    have hSX_e : SX = ∑ k : Fin #G, rk DX (e k) * r (e k) := by
      rw [hSX_fib, ← sum_orderEmbOfFin G (fun d ↦ r d * rk DX d)]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hSX_e]
    exact Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right _ (hrk_ge k)
  let L : ℕ := K ^ 2 / (4 * E)
  let lo : Finset (Fin #G) := Finset.univ.filter fun k : Fin #G ↦ k.val < L
  let hi : Finset (Fin #G) := Finset.univ.filter fun k : Fin #G ↦ L ≤ k.val
  let AL : ℕ := ∑ k ∈ lo, r (e k)
  let BL : ℕ := ∑ k ∈ hi, r (e k)
  have hAB : AL + BL = K := by
    rw [← hK_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin #G ↦ k.val < L)]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  have hcard_lo : #lo ≤ L := by
    have hsub : lo.image Fin.val ⊆ Finset.range L := fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    rw [← Finset.card_image_of_injective lo Fin.val_injective, ← Finset.card_range L]
    exact Finset.card_le_card hsub
  have hAL_sq : AL ^ 2 ≤ L * E := by
    have hcs := sq_sum_le_card_mul_sum_sq lo (fun k ↦ r (e k))
    have hsub_sq : ∑ k ∈ lo, r (e k) ^ 2 ≤ E := by
      rw [← hE_sum]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    exact hcs.trans (Nat.mul_le_mul hcard_lo hsub_sq)
  have h4AL : 4 * AL ^ 2 ≤ K ^ 2 := by
    calc 4 * AL ^ 2 ≤ 4 * (L * E) := Nat.mul_le_mul_left 4 hAL_sq
      _ = 4 * E * L := by ring
      _ ≤ K ^ 2 := Nat.mul_div_le (K ^ 2) (4 * E)
  have h2AL : 2 * AL ≤ K := by nlinarith
  have hK_le_2BL : K ≤ 2 * BL := by omega
  have hK_sq_lt : K ^ 2 ≤ 4 * E * (L + 1) := by
    have hdiv := Nat.div_add_mod (K ^ 2) (4 * E)
    have hmod := Nat.mod_lt (K ^ 2) (by omega : 0 < 4 * E)
    dsimp only [L] at *; nlinarith
  have hBL_S : (L + 1) * BL ≤ S := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
    have hkL : L ≤ k.val := (Finset.mem_filter.mp hk).2
    exact Nat.mul_le_mul_right _ (by omega)
  calc K ^ 3 = K ^ 2 * K := by ring
    _ ≤ (4 * E * (L + 1)) * (2 * BL) := Nat.mul_le_mul hK_sq_lt hK_le_2BL
    _ = 8 * E * ((L + 1) * BL) := by ring
    _ ≤ 8 * E * S := Nat.mul_le_mul_left (8 * E) hBL_S
    _ ≤ 8 * E * SX := Nat.mul_le_mul_left (8 * E) hS_le_SX
    _ ≤ 8 * (2 * SY) * SX := Nat.mul_le_mul_right SX (Nat.mul_le_mul_left 8 hE_le)
    _ = 16 * SX * SY := by ring

/-- Active rank-energy cancellation witness on `Fin 3 → ℤ`: for the arithmetic progression
`x i = i` and the quadratic sequence `y i = i ^ 2`, the consecutive `x`-gaps collide
(`x 1 - x 0 = x 2 - x 1 = 1`) while the consecutive `y`-gaps are distinct
(`y 1 - y 0 = 1 ≠ 3 = y 2 - y 1`), yielding cumulative difference ranks `SX = 2`, `SY = 3`, and
`(3 - 1) ^ 3 ≤ 16 * SX * SY` via `Finset.sub_one_pow_three_le_sixteen_mul_sum_rank`. -/
theorem sub_one_pow_three_le_sixteen_mul_sum_rank_witness :
    let x : Fin 3 → ℤ := fun i ↦ (i.val : ℤ)
    let y : Fin 3 → ℤ := fun i ↦ (i.val : ℤ) ^ 2
    let DX : Finset ℤ :=
      ((Finset.univ ×ˢ Finset.univ).filter fun ij : Fin 3 × Fin 3 ↦ ij.1 < ij.2).image
        fun ij ↦ x ij.2 - x ij.1
    let DY : Finset ℤ :=
      ((Finset.univ ×ˢ Finset.univ).filter fun ij : Fin 3 × Fin 3 ↦ ij.1 < ij.2).image
        fun ij ↦ y ij.2 - y ij.1
    let SX : ℕ := ∑ s : Fin (3 - 1),
      #(DX.filter (· ≤ x ⟨s.val + 1, by omega⟩ - x ⟨s.val, by omega⟩))
    let SY : ℕ := ∑ s : Fin (3 - 1),
      #(DY.filter (· ≤ y ⟨s.val + 1, by omega⟩ - y ⟨s.val, by omega⟩))
    x 1 - x 0 = x 2 - x 1 ∧ y 1 - y 0 ≠ y 2 - y 1 ∧
      SX = 2 ∧ SY = 3 ∧ (3 - 1) ^ 3 ≤ 16 * SX * SY := by
  intro x y DX DY SX SY
  have hgap : ∀ s s' : Fin (3 - 1), s < s' →
      x ⟨s.val + 1, by omega⟩ - x ⟨s.val, by omega⟩ =
        x ⟨s'.val + 1, by omega⟩ - x ⟨s'.val, by omega⟩ →
      y ⟨s.val + 1, by omega⟩ - y ⟨s.val, by omega⟩ ≠
        y ⟨s'.val + 1, by omega⟩ - y ⟨s'.val, by omega⟩ := by decide
  exact ⟨by decide, by decide, by decide, by decide,
    sub_one_pow_three_le_sixteen_mul_sum_rank hgap⟩

end RankEnergy

/-! ### Two-Level Nested Squeezing and Three-Shift Convex Expanders -/

section ThreeShiftExpander

private lemma mem_threeShift_comb {α : Type*} [DecidableEq α] [AddCommGroup α] {U V : Finset α}
    {u₁ u₂ u₃ u₄ v₁ v₂ v₃ : α} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hu₃ : u₃ ∈ U) (hu₄ : u₄ ∈ U)
    (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V) (hv₃ : v₃ ∈ V) :
    (u₁ + u₂) - (u₃ + u₄) + (v₁ + v₂) - v₃ ∈ 2 • U - 2 • U + 2 • V - V := by
  refine Finset.sub_mem_sub ?_ hv₃
  refine Finset.add_mem_add ?_ (by rw [two_nsmul]; exact Finset.add_mem_add hv₁ hv₂)
  refine Finset.sub_mem_sub (by rw [two_nsmul]; exact Finset.add_mem_add hu₁ hu₂)
    (by rw [two_nsmul]; exact Finset.add_mem_add hu₃ hu₄)

private lemma card_mul_rank_le_squeezed {N : ℕ} (hN : 2 ≤ N) {S : Finset ℝ}
    {lo hi g : Fin N → ℝ} {Φ₀ : Fin (N - N / 2) → ℝ → ℝ}
    (hg_pos : ∀ i, 0 < g i) (hsep : ∀ p p' : Fin N, p < p' → hi p ≤ lo p')
    (hg_mono : StrictMono g)
    (hΦ_Ioo : ∀ (q : Fin (N - N / 2)) (t : ℝ), 0 < t → t < g ⟨N / 2 + q.val, by omega⟩ →
      lo ⟨N / 2 + q.val, by omega⟩ < Φ₀ q t ∧ Φ₀ q t < hi ⟨N / 2 + q.val, by omega⟩)
    (hΦ_inj : ∀ q : Fin (N - N / 2), Function.Injective (Φ₀ q))
    (hΦ_mem : ∀ (q : Fin (N - N / 2)) (s : Fin (N / 2)) (c b : Fin (N / 2 + 1)), c < b →
      Φ₀ q (g ⟨s.val + 1, by omega⟩ - (g ⟨b.val, by omega⟩ - g ⟨c.val, by omega⟩)) ∈ S) :
    let M : ℕ := N / 2 + 1
    let x : Fin M → ℝ := fun i ↦ g ⟨i.val, by omega⟩
    let DX : Finset ℝ :=
      ((Finset.univ ×ˢ Finset.univ).filter fun ij : Fin M × Fin M ↦ ij.1 < ij.2).image
        fun ij ↦ x ij.2 - x ij.1
    let SX : ℕ := ∑ s : Fin (M - 1),
      #(DX.filter (· ≤ x ⟨s.val + 1, by omega⟩ - x ⟨s.val, by omega⟩))
    (N - N / 2) * SX ≤ #S := by
  classical
  intro M x DX SX
  let P : ℕ := N - N / 2
  let dom : Finset (Fin P × Sigma fun _ : Fin (M - 1) ↦ ℝ) :=
    Finset.univ ×ˢ (Finset.univ.sigma fun s : Fin (M - 1) ↦
      DX.filter (· ≤ x ⟨s.val + 1, by omega⟩ - x ⟨s.val, by omega⟩))
  have hdom_card : #dom = P * SX := by
    simp only [dom, Finset.card_product, Finset.card_fin, Finset.card_sigma, SX]
  let Φ : (Fin P × Sigma fun _ : Fin (M - 1) ↦ ℝ) → ℝ :=
    fun ⟨q, ⟨s, d⟩⟩ ↦ Φ₀ q (x ⟨s.val + 1, by omega⟩ - d)
  have hd_pos : ∀ {d : ℝ}, d ∈ DX → 0 < d := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨c, b⟩, hcb, rfl⟩
    exact sub_pos.mpr (hg_mono (Fin.mk_lt_mk.mpr (Finset.mem_filter.mp hcb).2))
  have hΦ_bounds : ∀ z ∈ dom,
      let q := z.1; let s := z.2.1; let d := z.2.2; let p : Fin N := ⟨N / 2 + q.val, by omega⟩
      g ⟨s.val, by omega⟩ ≤ g ⟨s.val + 1, by omega⟩ - d ∧
        g ⟨s.val + 1, by omega⟩ - d < g ⟨s.val + 1, by omega⟩ ∧
        lo p < Φ z ∧ Φ z < hi p := by
    rintro ⟨q, ⟨s, d⟩⟩ hz
    rcases Finset.mem_product.mp hz with ⟨_, hsig⟩
    rcases Finset.mem_filter.mp (Finset.mem_sigma.mp hsig).2 with ⟨hd_DX, hd_le⟩
    have hdp : 0 < d := hd_pos hd_DX
    have hg0 : 0 < g ⟨s.val, by omega⟩ := hg_pos ⟨s.val, by omega⟩
    have hd_le' : d ≤ g ⟨s.val + 1, by omega⟩ - g ⟨s.val, by omega⟩ := hd_le
    have hle_p : g ⟨s.val + 1, by omega⟩ ≤ g ⟨N / 2 + q.val, by omega⟩ :=
      hg_mono.monotone (Fin.mk_le_mk.mpr (by omega))
    have hIoo := hΦ_Ioo q (g ⟨s.val + 1, by omega⟩ - d) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith, hIoo.1, hIoo.2⟩
  have hΦ_maps : ∀ z ∈ dom, Φ z ∈ S := by
    rintro ⟨q, ⟨s, d⟩⟩ hz
    rcases Finset.mem_product.mp hz with ⟨_, hsig⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hsig).2).1 with
      ⟨⟨c, b⟩, hcb, rfl⟩
    exact hΦ_mem q ⟨s.val, by omega⟩ c b (Finset.mem_filter.mp hcb).2
  have hΦ_inj_dom : Set.InjOn Φ dom := by
    rintro ⟨q₁, ⟨s₁, d₁⟩⟩ hz₁ ⟨q₂, ⟨s₂, d₂⟩⟩ hz₂ heq
    obtain ⟨hlo₁, hhi₁, hL₁, hR₁⟩ := hΦ_bounds _ hz₁
    obtain ⟨hlo₂, hhi₂, hL₂, hR₂⟩ := hΦ_bounds _ hz₂
    have hq : q₁ = q₂ := by
      rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
      · have hlt_v : q₁.val < q₂.val := hlt
        have hp := hsep ⟨N / 2 + q₁.val, by omega⟩ ⟨N / 2 + q₂.val, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))
        linarith
      · rfl
      · have hgt_v : q₂.val < q₁.val := hgt
        have hp := hsep ⟨N / 2 + q₂.val, by omega⟩ ⟨N / 2 + q₁.val, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))
        linarith
    subst hq
    have hsub_eq : g ⟨s₁.val + 1, by omega⟩ - d₁ = g ⟨s₂.val + 1, by omega⟩ - d₂ := hΦ_inj q₁ heq
    have hs : s₁ = s₂ := by
      rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
      · have hstep : s₁.val + 1 ≤ s₂.val := hlt
        have hgle := hg_mono.monotone (Fin.mk_le_mk.mpr hstep :
          (⟨s₁.val + 1, by omega⟩ : Fin N) ≤ ⟨s₂.val, by omega⟩)
        linarith
      · rfl
      · have hstep : s₂.val + 1 ≤ s₁.val := hgt
        have hgle := hg_mono.monotone (Fin.mk_le_mk.mpr hstep :
          (⟨s₂.val + 1, by omega⟩ : Fin N) ≤ ⟨s₁.val, by omega⟩)
        linarith
    subst hs
    have hd : d₁ = d₂ := by linarith
    subst hd; rfl
  rw [← hdom_card]
  exact Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj_dom

/-- **Exact log-free three-shift convex expander bound**: if `f` is strictly increasing and strictly
convex on `D`, `h₁ < h₂ < h₃`, the consecutive shift differences `(f(a + h₂) - f(a + h₁),
f(a + h₃) - f(a + h₂))` lie on the graph of a strictly convex or strictly concave function `φ` on
`I` for all `a ∈ A`, and consecutive sorted elements of `A` have gap at least
`max (h₂ - h₁) (h₃ - h₂)`, then `#A ^ 5 ≤ 1728 * (#S₁ * #S₂)` where `U_r = A.image (f(· + h_r))`,
`S₁ = 2 • U₁ - 2 • U₁ + 2 • U₂ - U₂`, and `S₂ = 2 • U₃ - 2 • U₃ + 2 • U₂ - U₂`. -/
theorem card_threeShift_expander_ge_nat {D I : Set ℝ} {f φ : ℝ → ℝ} {h₁ h₂ h₃ : ℝ}
    {A : Finset ℝ} (hf_mono : StrictMonoOn f D) (hf_conv : StrictConvexOn ℝ D f)
    (hφ : StrictConvexOn ℝ I φ ∨ StrictConcaveOn ℝ I φ) (hh₁₂ : h₁ < h₂) (hh₂₃ : h₂ < h₃)
    (hAD : ∀ a ∈ A, a + h₁ ∈ D ∧ a + h₂ ∈ D ∧ a + h₃ ∈ D)
    (hAI : ∀ a ∈ A, f (a + h₂) - f (a + h₁) ∈ I)
    (hgraph : ∀ a ∈ A, f (a + h₃) - f (a + h₂) = φ (f (a + h₂) - f (a + h₁)))
    (hsp : ∀ (i : ℕ) (hi : i + 1 < #A),
      max (h₂ - h₁) (h₃ - h₂) ≤
        A.orderEmbOfFin rfl ⟨i + 1, hi⟩ - A.orderEmbOfFin rfl ⟨i, Nat.lt_of_succ_lt hi⟩) :
    let U₁ := A.image fun a ↦ f (a + h₁)
    let U₂ := A.image fun a ↦ f (a + h₂)
    let U₃ := A.image fun a ↦ f (a + h₃)
    #A ^ 5 ≤ 1728 * (#(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂)) := by
  intro U₁ U₂ U₃
  rcases eq_zero_or_pos #A with h0 | hpos
  · rw [h0]; simp
  rcases lt_or_ge #A 2 with h1 | hN
  · have hA1 : #A = 1 := by omega
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hpos
    have hu₀ : f (a₀ + h₁) ∈ U₁ := Finset.mem_image_of_mem _ ha₀
    have hv₀ : f (a₀ + h₂) ∈ U₂ := Finset.mem_image_of_mem _ ha₀
    have hw₀ : f (a₀ + h₃) ∈ U₃ := Finset.mem_image_of_mem _ ha₀
    have hS₁ : 1 ≤ #(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) :=
      Finset.card_pos.mpr ⟨_, mem_threeShift_comb hu₀ hu₀ hu₀ hu₀ hv₀ hv₀ hv₀⟩
    have hS₂ : 1 ≤ #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂) :=
      Finset.card_pos.mpr ⟨_, mem_threeShift_comb hw₀ hw₀ hw₀ hw₀ hv₀ hv₀ hv₀⟩
    rw [hA1]; nlinarith
  let a := A.orderEmbOfFin rfl
  have ha_mem : ∀ i : Fin #A, a i ∈ A := Finset.orderEmbOfFin_mem A rfl
  have hpair := forall_le_sub_orderEmbOfFin_iff.mp hsp
  let u : Fin #A → ℝ := fun i ↦ f (a i + h₁)
  let v : Fin #A → ℝ := fun i ↦ f (a i + h₂)
  let w : Fin #A → ℝ := fun i ↦ f (a i + h₃)
  have hu_mem : ∀ i, u i ∈ U₁ := fun i ↦ Finset.mem_image_of_mem _ (ha_mem i)
  have hv_mem : ∀ i, v i ∈ U₂ := fun i ↦ Finset.mem_image_of_mem _ (ha_mem i)
  have hw_mem : ∀ i, w i ∈ U₃ := fun i ↦ Finset.mem_image_of_mem _ (ha_mem i)
  have huv : ∀ i, u i < v i := fun i ↦
    hf_mono (hAD _ (ha_mem i)).1 (hAD _ (ha_mem i)).2.1 (by linarith)
  have hvw : ∀ i, v i < w i := fun i ↦
    hf_mono (hAD _ (ha_mem i)).2.1 (hAD _ (ha_mem i)).2.2 (by linarith)
  have hsep₁ : ∀ p p' : Fin #A, p < p' → v p ≤ u p' := fun p p' hlt ↦ by
    have hgap := hpair _ (ha_mem p) _ (ha_mem p') (a.strictMono hlt)
    exact hf_mono.monotoneOn (hAD _ (ha_mem p)).2.1 (hAD _ (ha_mem p')).1
      (by linarith [le_max_left (h₂ - h₁) (h₃ - h₂)])
  have hsep₂ : ∀ p p' : Fin #A, p < p' → w p ≤ v p' := fun p p' hlt ↦ by
    have hgap := hpair _ (ha_mem p) _ (ha_mem p') (a.strictMono hlt)
    exact hf_mono.monotoneOn (hAD _ (ha_mem p)).2.2 (hAD _ (ha_mem p')).2.1
      (by linarith [le_max_right (h₂ - h₁) (h₃ - h₂)])
  have hx₀_mono : StrictMono (fun i : Fin #A ↦ v i - u i) := fun i j hij ↦ by
    have hal : a i < a j := a.strictMono hij
    have hconv := hf_conv.sub_lt_sub_of_lt (s := a i + h₁) (t := a j + h₁) (δ := h₂ - h₁)
      (by linarith) (by linarith) (hAD _ (ha_mem i)).1
      (by rw [show a j + h₁ + (h₂ - h₁) = a j + h₂ by ring]; exact (hAD _ (ha_mem j)).2.1)
    simpa only [u, v, show a i + h₁ + (h₂ - h₁) = a i + h₂ by ring,
      show a j + h₁ + (h₂ - h₁) = a j + h₂ by ring] using hconv
  have hy₀_mono : StrictMono (fun i : Fin #A ↦ w i - v i) := fun i j hij ↦ by
    have hal : a i < a j := a.strictMono hij
    have hconv := hf_conv.sub_lt_sub_of_lt (s := a i + h₂) (t := a j + h₂) (δ := h₃ - h₂)
      (by linarith) (by linarith) (hAD _ (ha_mem i)).2.1
      (by rw [show a j + h₂ + (h₃ - h₂) = a j + h₃ by ring]; exact (hAD _ (ha_mem j)).2.2)
    simpa only [v, w, show a i + h₂ + (h₃ - h₂) = a i + h₃ by ring,
      show a j + h₂ + (h₃ - h₂) = a j + h₃ by ring] using hconv
  let K : ℕ := #A / 2
  let M : ℕ := K + 1
  let P : ℕ := #A - K
  let x : Fin M → ℝ := fun i ↦ v ⟨i.val, by omega⟩ - u ⟨i.val, by omega⟩
  let y : Fin M → ℝ := fun i ↦ w ⟨i.val, by omega⟩ - v ⟨i.val, by omega⟩
  have hgap_xy : ∀ s s' : Fin (M - 1), s < s' →
      x ⟨s.val + 1, by omega⟩ - x ⟨s.val, by omega⟩ =
        x ⟨s'.val + 1, by omega⟩ - x ⟨s'.val, by omega⟩ →
      y ⟨s.val + 1, by omega⟩ - y ⟨s.val, by omega⟩ ≠
        y ⟨s'.val + 1, by omega⟩ - y ⟨s'.val, by omega⟩ := by
    intro s s' hss' hxeq
    let δ : ℝ := x ⟨s.val + 1, by omega⟩ - x ⟨s.val, by omega⟩
    have hδ : 0 < δ := sub_pos.mpr (hx₀_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self s.val)))
    have hxs_lt : x ⟨s.val, by omega⟩ < x ⟨s'.val, by omega⟩ := hx₀_mono (Fin.mk_lt_mk.mpr hss')
    have hsI : x ⟨s.val, by omega⟩ ∈ I := hAI _ (ha_mem ⟨s.val, by omega⟩)
    have hs'I : x ⟨s'.val, by omega⟩ + δ ∈ I := by
      rw [show x ⟨s'.val, by omega⟩ + δ = x ⟨s'.val + 1, by omega⟩ by dsimp only [δ]; linarith]
      exact hAI _ (ha_mem ⟨s'.val + 1, by omega⟩)
    have hy_eq : ∀ i : Fin M, y i = φ (x i) := fun i ↦ hgraph _ (ha_mem ⟨i.val, by omega⟩)
    rw [hy_eq, hy_eq, hy_eq, hy_eq,
      show x ⟨s.val + 1, by omega⟩ = x ⟨s.val, by omega⟩ + δ by dsimp only [δ]; ring,
      show x ⟨s'.val + 1, by omega⟩ = x ⟨s'.val, by omega⟩ + δ by dsimp only [δ]; linarith]
    rcases hφ with hφ_conv | hφ_conc
    · exact ne_of_lt (hφ_conv.sub_lt_sub_of_lt hxs_lt hδ hsI hs'I)
    · exact ne_of_gt (hφ_conc.sub_lt_sub_of_lt hxs_lt hδ hsI hs'I)
  have hrank := sub_one_pow_three_le_sixteen_mul_sum_rank hgap_xy
  have hleft := card_mul_rank_le_squeezed hN (S := 2 • U₁ - 2 • U₁ + 2 • U₂ - U₂)
    (lo := u) (hi := v) (g := fun i ↦ v i - u i)
    (Φ₀ := fun q t ↦ u ⟨K + q.val, by omega⟩ + t)
    (fun i ↦ sub_pos.mpr (huv i)) hsep₁ hx₀_mono
    (fun q t ht htg ↦ ⟨by linarith, by linarith⟩)
    (fun q t₁ t₂ h ↦ by linarith)
    (fun q s c b _ ↦ by
      have hid : u ⟨K + q.val, by omega⟩ +
          ((v ⟨s.val + 1, by omega⟩ - u ⟨s.val + 1, by omega⟩) -
            ((v ⟨b.val, by omega⟩ - u ⟨b.val, by omega⟩) - (v ⟨c.val, by omega⟩ -
              u ⟨c.val, by omega⟩))) =
          (u ⟨K + q.val, by omega⟩ + u ⟨b.val, by omega⟩) -
            (u ⟨s.val + 1, by omega⟩ + u ⟨c.val, by omega⟩) +
            (v ⟨s.val + 1, by omega⟩ + v ⟨c.val, by omega⟩) - v ⟨b.val, by omega⟩ := by ring
      rw [hid]
      exact mem_threeShift_comb (hu_mem _) (hu_mem _) (hu_mem _) (hu_mem _)
        (hv_mem _) (hv_mem _) (hv_mem _))
  have hright := card_mul_rank_le_squeezed hN (S := 2 • U₃ - 2 • U₃ + 2 • U₂ - U₂)
    (lo := v) (hi := w) (g := fun i ↦ w i - v i)
    (Φ₀ := fun q t ↦ w ⟨K + q.val, by omega⟩ - t)
    (fun i ↦ sub_pos.mpr (hvw i)) hsep₂ hy₀_mono
    (fun q t ht htg ↦ ⟨by linarith, by linarith⟩)
    (fun q t₁ t₂ h ↦ by linarith)
    (fun q s c b _ ↦ by
      have hid : w ⟨K + q.val, by omega⟩ -
          ((w ⟨s.val + 1, by omega⟩ - v ⟨s.val + 1, by omega⟩) -
            ((w ⟨b.val, by omega⟩ - v ⟨b.val, by omega⟩) - (w ⟨c.val, by omega⟩ -
              v ⟨c.val, by omega⟩))) =
          (w ⟨K + q.val, by omega⟩ + w ⟨b.val, by omega⟩) -
            (w ⟨s.val + 1, by omega⟩ + w ⟨c.val, by omega⟩) +
            (v ⟨s.val + 1, by omega⟩ + v ⟨c.val, by omega⟩) - v ⟨b.val, by omega⟩ := by ring
      rw [hid]
      exact mem_threeShift_comb (hw_mem _) (hw_mem _) (hw_mem _) (hw_mem _)
        (hv_mem _) (hv_mem _) (hv_mem _))
  have hN2 : #A ^ 2 ≤ 4 * P ^ 2 := by
    calc #A ^ 2 ≤ (2 * P) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * P ^ 2 := by ring
  have hN3 : #A ^ 3 ≤ 27 * (M - 1) ^ 3 := by
    calc #A ^ 3 ≤ (3 * (M - 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 27 * (M - 1) ^ 3 := by ring
  calc #A ^ 5 = #A ^ 2 * #A ^ 3 := by ring
    _ ≤ (4 * P ^ 2) * (27 * (M - 1) ^ 3) := Nat.mul_le_mul hN2 hN3
    _ = 108 * P ^ 2 * (M - 1) ^ 3 := by ring
    _ ≤ 108 * P ^ 2 * (16 * _ * _) := Nat.mul_le_mul_left _ hrank
    _ = 1728 * ((P * _) * (P * _)) := by ring
    _ ≤ 1728 * (#(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂)) :=
      Nat.mul_le_mul_left 1728 (Nat.mul_le_mul hleft hright)

/-- Real log-free form of `Finset.card_threeShift_expander_ge_nat`: under the same three-shift
convexity and gap hypotheses on `D`, `(#A : ℝ) ^ 5 / 1728 ≤ (#S₁ : ℝ) * (#S₂ : ℝ)`. -/
theorem card_threeShift_expander_ge_real {D I : Set ℝ} {f φ : ℝ → ℝ} {h₁ h₂ h₃ : ℝ}
    {A : Finset ℝ} (hf_mono : StrictMonoOn f D) (hf_conv : StrictConvexOn ℝ D f)
    (hφ : StrictConvexOn ℝ I φ ∨ StrictConcaveOn ℝ I φ) (hh₁₂ : h₁ < h₂) (hh₂₃ : h₂ < h₃)
    (hAD : ∀ a ∈ A, a + h₁ ∈ D ∧ a + h₂ ∈ D ∧ a + h₃ ∈ D)
    (hAI : ∀ a ∈ A, f (a + h₂) - f (a + h₁) ∈ I)
    (hgraph : ∀ a ∈ A, f (a + h₃) - f (a + h₂) = φ (f (a + h₂) - f (a + h₁)))
    (hsp : ∀ (i : ℕ) (hi : i + 1 < #A),
      max (h₂ - h₁) (h₃ - h₂) ≤
        A.orderEmbOfFin rfl ⟨i + 1, hi⟩ - A.orderEmbOfFin rfl ⟨i, Nat.lt_of_succ_lt hi⟩) :
    let U₁ := A.image fun a ↦ f (a + h₁)
    let U₂ := A.image fun a ↦ f (a + h₂)
    let U₃ := A.image fun a ↦ f (a + h₃)
    (#A : ℝ) ^ 5 / 1728 ≤
      (#(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) : ℝ) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂) := by
  intro U₁ U₂ U₃
  have hnat := card_threeShift_expander_ge_nat hf_mono hf_conv hφ hh₁₂ hh₂₃ hAD hAI hgraph hsp
  have hcast : (#A : ℝ) ^ 5 ≤ 1728 *
      ((#(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) : ℝ) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂)) := by
    exact_mod_cast hnat
  linarith

/-- Logarithmic three-shift convex expander bound on `D`: when `2 ≤ #A`, under the hypotheses of
`Finset.card_threeShift_expander_ge_nat`, one has
`((Real.log 2) ^ 3 / 1728) * (#A : ℝ) ^ 5 / (Real.log (#A : ℝ)) ^ 3 ≤ (#S₁ : ℝ) * (#S₂ : ℝ)`. -/
theorem card_threeShift_expander_ge_div_log_cube {D I : Set ℝ} {f φ : ℝ → ℝ} {h₁ h₂ h₃ : ℝ}
    {A : Finset ℝ} (hf_mono : StrictMonoOn f D) (hf_conv : StrictConvexOn ℝ D f)
    (hφ : StrictConvexOn ℝ I φ ∨ StrictConcaveOn ℝ I φ) (hh₁₂ : h₁ < h₂) (hh₂₃ : h₂ < h₃)
    (hAD : ∀ a ∈ A, a + h₁ ∈ D ∧ a + h₂ ∈ D ∧ a + h₃ ∈ D)
    (hAI : ∀ a ∈ A, f (a + h₂) - f (a + h₁) ∈ I)
    (hgraph : ∀ a ∈ A, f (a + h₃) - f (a + h₂) = φ (f (a + h₂) - f (a + h₁)))
    (hsp : ∀ (i : ℕ) (hi : i + 1 < #A),
      max (h₂ - h₁) (h₃ - h₂) ≤
        A.orderEmbOfFin rfl ⟨i + 1, hi⟩ - A.orderEmbOfFin rfl ⟨i, Nat.lt_of_succ_lt hi⟩)
    (hA : 2 ≤ #A) :
    let U₁ := A.image fun a ↦ f (a + h₁)
    let U₂ := A.image fun a ↦ f (a + h₂)
    let U₃ := A.image fun a ↦ f (a + h₃)
    ((Real.log 2) ^ 3 / 1728) * (#A : ℝ) ^ 5 / (Real.log (#A : ℝ)) ^ 3 ≤
      (#(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) : ℝ) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂) := by
  intro U₁ U₂ U₃
  have hreal := card_threeShift_expander_ge_real hf_mono hf_conv hφ hh₁₂ hh₂₃ hAD hAI hgraph hsp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log 2 ≤ Real.log (#A : ℝ) :=
    Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hA)
  have hlogA_pos : 0 < Real.log (#A : ℝ) := hlog2_pos.trans_le hlog_le
  have hdiv_le : (Real.log 2) ^ 3 / (Real.log (#A : ℝ)) ^ 3 ≤ 1 :=
    (div_le_one (pow_pos hlogA_pos 3)).mpr (pow_le_pow_left₀ hlog2_pos.le hlog_le 3)
  rw [show ((Real.log 2) ^ 3 / 1728) * (#A : ℝ) ^ 5 / (Real.log (#A : ℝ)) ^ 3 =
    ((Real.log 2) ^ 3 / (Real.log (#A : ℝ)) ^ 3) * ((#A : ℝ) ^ 5 / 1728) by ring]
  exact (mul_le_of_le_one_left (by positivity) hdiv_le).trans hreal

/-- Global `ℝ` specialization of `Finset.card_threeShift_expander_ge_nat` when `f : ℝ → ℝ` is
globally strictly increasing and strictly convex and `f(t + h₃) - f(t + h₂) = φ(f(t + h₂) -
f(t + h₁))` for a function `φ` strictly convex or strictly concave on the range of
`t ↦ f(t + h₂) - f(t + h₁)`. -/
theorem card_threeShift_expander_ge_nat_univ {f φ : ℝ → ℝ} {h₁ h₂ h₃ : ℝ} {A : Finset ℝ}
    (hf_mono : StrictMono f) (hf_conv : StrictConvexOn ℝ Set.univ f)
    (hφ : StrictConvexOn ℝ (Set.range fun t ↦ f (t + h₂) - f (t + h₁)) φ ∨
      StrictConcaveOn ℝ (Set.range fun t ↦ f (t + h₂) - f (t + h₁)) φ)
    (hh₁₂ : h₁ < h₂) (hh₂₃ : h₂ < h₃)
    (hgraph : ∀ t : ℝ, f (t + h₃) - f (t + h₂) = φ (f (t + h₂) - f (t + h₁)))
    (hsp : ∀ (i : ℕ) (hi : i + 1 < #A),
      max (h₂ - h₁) (h₃ - h₂) ≤
        A.orderEmbOfFin rfl ⟨i + 1, hi⟩ - A.orderEmbOfFin rfl ⟨i, Nat.lt_of_succ_lt hi⟩) :
    let U₁ := A.image fun a ↦ f (a + h₁)
    let U₂ := A.image fun a ↦ f (a + h₂)
    let U₃ := A.image fun a ↦ f (a + h₃)
    #A ^ 5 ≤ 1728 * (#(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂)) :=
  card_threeShift_expander_ge_nat (hf_mono.strictMonoOn Set.univ) hf_conv hφ hh₁₂ hh₂₃
    (fun _ _ ↦ ⟨trivial, trivial, trivial⟩) (fun a _ ↦ ⟨a, rfl⟩) (fun a _ ↦ hgraph a) hsp

/-- Global `ℝ` real-valued specialization of `Finset.card_threeShift_expander_ge_real`. -/
theorem card_threeShift_expander_ge_real_univ {f φ : ℝ → ℝ} {h₁ h₂ h₃ : ℝ} {A : Finset ℝ}
    (hf_mono : StrictMono f) (hf_conv : StrictConvexOn ℝ Set.univ f)
    (hφ : StrictConvexOn ℝ (Set.range fun t ↦ f (t + h₂) - f (t + h₁)) φ ∨
      StrictConcaveOn ℝ (Set.range fun t ↦ f (t + h₂) - f (t + h₁)) φ)
    (hh₁₂ : h₁ < h₂) (hh₂₃ : h₂ < h₃)
    (hgraph : ∀ t : ℝ, f (t + h₃) - f (t + h₂) = φ (f (t + h₂) - f (t + h₁)))
    (hsp : ∀ (i : ℕ) (hi : i + 1 < #A),
      max (h₂ - h₁) (h₃ - h₂) ≤
        A.orderEmbOfFin rfl ⟨i + 1, hi⟩ - A.orderEmbOfFin rfl ⟨i, Nat.lt_of_succ_lt hi⟩) :
    let U₁ := A.image fun a ↦ f (a + h₁)
    let U₂ := A.image fun a ↦ f (a + h₂)
    let U₃ := A.image fun a ↦ f (a + h₃)
    (#A : ℝ) ^ 5 / 1728 ≤
      (#(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) : ℝ) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂) :=
  card_threeShift_expander_ge_real (hf_mono.strictMonoOn Set.univ) hf_conv hφ hh₁₂ hh₂₃
    (fun _ _ ↦ ⟨trivial, trivial, trivial⟩) (fun a _ ↦ ⟨a, rfl⟩) (fun a _ ↦ hgraph a) hsp

/-- Global `ℝ` logarithmic specialization of `Finset.card_threeShift_expander_ge_div_log_cube` for
`2 ≤ #A`. -/
theorem card_threeShift_expander_ge_div_log_cube_univ {f φ : ℝ → ℝ} {h₁ h₂ h₃ : ℝ}
    {A : Finset ℝ} (hf_mono : StrictMono f) (hf_conv : StrictConvexOn ℝ Set.univ f)
    (hφ : StrictConvexOn ℝ (Set.range fun t ↦ f (t + h₂) - f (t + h₁)) φ ∨
      StrictConcaveOn ℝ (Set.range fun t ↦ f (t + h₂) - f (t + h₁)) φ)
    (hh₁₂ : h₁ < h₂) (hh₂₃ : h₂ < h₃)
    (hgraph : ∀ t : ℝ, f (t + h₃) - f (t + h₂) = φ (f (t + h₂) - f (t + h₁)))
    (hsp : ∀ (i : ℕ) (hi : i + 1 < #A),
      max (h₂ - h₁) (h₃ - h₂) ≤
        A.orderEmbOfFin rfl ⟨i + 1, hi⟩ - A.orderEmbOfFin rfl ⟨i, Nat.lt_of_succ_lt hi⟩)
    (hA : 2 ≤ #A) :
    let U₁ := A.image fun a ↦ f (a + h₁)
    let U₂ := A.image fun a ↦ f (a + h₂)
    let U₃ := A.image fun a ↦ f (a + h₃)
    ((Real.log 2) ^ 3 / 1728) * (#A : ℝ) ^ 5 / (Real.log (#A : ℝ)) ^ 3 ≤
      (#(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) : ℝ) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂) :=
  card_threeShift_expander_ge_div_log_cube (hf_mono.strictMonoOn Set.univ) hf_conv hφ hh₁₂ hh₂₃
    (fun _ _ ↦ ⟨trivial, trivial, trivial⟩) (fun a _ ↦ ⟨a, rfl⟩) (fun a _ ↦ hgraph a) hsp hA

end ThreeShiftExpander

end Finset
