module

public import PaperLib.Analysis.BanachLocalTheory.SpreadingModel

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.UniformSpace.Compact

/-!
# Brunel--Sucheston Spreading Model Extraction and Difference Sequences

This module develops the Ramsey-theoretic extraction of approximately spreading tuples and
the Brunel--Sucheston difference-sequence symmetrization for spreading seminorms on finitely
supported sequences `ℕ →₀ 𝕜`:

- `PaperLib.expect_rademacher_sum_sq`: Rademacher orthogonality
  `𝔼 ε : Fin n → ZMod 2, (∑ i, rademacherChar ℝ (ε i)) ^ 2 = n`.
- `PaperLib.diffEmbed`: the difference embedding `a ↦ ∑ i, a i • (e_{2i} - e_{2i+1})` together
  with its algebraic and support API (`diffEmbed_apply`, `diffEmbed_zero`, `diffEmbed_add`,
  `diffEmbed_smul`, `diffEmbed_single`, `diffEmbed_support_subset`).
- `PaperLib.exists_approx_spreading_tuple`: finite Ramsey extraction of a `δ`-approximately
  spreading order-preserving subtuple `e : Fin m ↪o Fin N` from any `C₀`-bounded tuple
  `x : Fin N → X`.
- `PaperLib.diff_seminorm_pos_of_rademacher_lt` and `PaperLib.diff_seminorm_pos`: positivity
  `0 < ν₀ (e₀ - e₁)` for any spreading seminorm `ν₀` with `0 < ν₀ (e₀)` and sub-Euclidean
  Rademacher second-moment growth `o(√(n j))`.
- `PaperLib.diff_spread_eq` and `PaperLib.diff_suppression_uncond`: spreading invariance and
  suppression `1`-unconditionality of the difference seminorm `a ↦ ν₀ (diffEmbed a)`.
- `PaperLib.exists_spreadingNorm_of_no_cotype`: combining Pisier pruning with the above tools to
  extract a spreading norm `μ₀` finitely representable in `X` with
  `μ₀ (constBlock 𝕜 m) ≤ C * m ^ (1 / q₀ + 2 * ε)` for all `m ≥ 1` whenever `X` has no Rademacher
  cotype `r < q₀` (`2 < q₀`).
-/

public section

noncomputable section

open Filter Finset Real
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib

open TauCeti

section BrunelSucheston

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Rademacher orthogonality: `𝔼 ε : Fin n → ZMod 2, (∑ i, rademacherChar ℝ (ε i))² = n`. -/
lemma expect_rademacher_sum_sq (n : ℕ) :
    𝔼 ε : Fin n → ZMod 2, (∑ i : Fin n, rademacherChar ℝ (ε i)) ^ 2 = (n : ℝ) := by
  have hexp (ε : Fin n → ZMod 2) :
      (∑ i : Fin n, rademacherChar ℝ (ε i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, rademacherChar ℝ (ε i) * rademacherChar ℝ (ε j) := by
    rw [sq, sum_mul_sum]
  simp_rw [hexp]
  rw [expect_sum_comm]
  have hinner (i : Fin n) :
      𝔼 ε : Fin n → ZMod 2, ∑ j : Fin n, rademacherChar ℝ (ε i) * rademacherChar ℝ (ε j) = 1 := by
    rw [expect_sum_comm]
    rw [Finset.sum_eq_single i]
    · have hsq (ε : Fin n → ZMod 2) : rademacherChar ℝ (ε i) * rademacherChar ℝ (ε i) = 1 := by
        rw [rademacherChar_apply]; split_ifs <;> norm_num
      simp_rw [hsq]
      rw [expect_const]; simp
    · intro j _ hji
      let flip : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
        { toFun := fun ε ↦ Function.update ε i (ε i + 1)
          invFun := fun ε ↦ Function.update ε i (ε i + 1)
          left_inv := fun ε ↦ by
            ext k
            by_cases hk : k = i
            · subst hk
              have h2 : (1 : ZMod 2) + 1 = 0 := by decide
              simp [Function.update_self, add_assoc, h2]
            · simp [Function.update_of_ne hk]
          right_inv := fun ε ↦ by
            ext k
            by_cases hk : k = i
            · subst hk
              have h2 : (1 : ZMod 2) + 1 = 0 := by decide
              simp [Function.update_self, add_assoc, h2]
            · simp [Function.update_of_ne hk] }
      have hneg : 𝔼 ε : Fin n → ZMod 2, rademacherChar ℝ (ε i) * rademacherChar ℝ (ε j) =
          -(𝔼 ε : Fin n → ZMod 2, rademacherChar ℝ (ε i) * rademacherChar ℝ (ε j)) := by
        conv_lhs => rw [← Fintype.expect_equiv flip
          (fun ε ↦ rademacherChar ℝ (flip ε i) * rademacherChar ℝ (flip ε j))
          (fun ε ↦ rademacherChar ℝ (ε i) * rademacherChar ℝ (ε j)) (fun _ ↦ rfl)]
        have hneg_exp : -(𝔼 ε : Fin n → ZMod 2,
            rademacherChar ℝ (ε i) * rademacherChar ℝ (ε j)) =
            𝔼 ε : Fin n → ZMod 2, -(rademacherChar ℝ (ε i) * rademacherChar ℝ (ε j)) := by
          simp [Finset.expect_eq_sum_div_card, Finset.sum_neg_distrib, neg_div]
        rw [hneg_exp]
        refine expect_congr rfl fun ε _ ↦ ?_
        dsimp [flip]
        rw [Function.update_self, Function.update_of_ne hji]
        have hflip : rademacherChar ℝ (ε i + 1) = -rademacherChar ℝ (ε i) := by
          rw [rademacherChar_apply, rademacherChar_apply]
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          have hcases : ε i = 0 ∨ ε i = 1 := by
            have hlt := ZMod.val_lt (ε i)
            rcases (by omega : (ε i).val = 0 ∨ (ε i).val = 1) with h0 | h1
            · left; exact (ZMod.val_eq_zero _).1 h0
            · right; rw [← ZMod.natCast_zmod_val (ε i), h1]; simp
          rcases hcases with h0 | h1
          · simp [h0, h10]
          · simp [h1, h10, h11]
        rw [hflip]
        ring
      linarith
    · intro h; exact absurd (mem_univ _) h
  simp_rw [hinner]
  simp

/-- Difference embedding `diffEmbed a = ∑ i, a i • (e_{2i} - e_{2i+1})` on finitely supported
sequences `ℕ →₀ 𝕜`. -/
def diffEmbed (a : ℕ →₀ 𝕜) : ℕ →₀ 𝕜 :=
  ∑ i ∈ a.support, a i • (Finsupp.single (2 * i) (1 : 𝕜) - Finsupp.single (2 * i + 1) (1 : 𝕜))

/-- Coordinate formula for `diffEmbed a`: even index `2i` carries `a i` and odd index `2i + 1`
carries `-a i`. -/
lemma diffEmbed_apply (a : ℕ →₀ 𝕜) (k : ℕ) :
    diffEmbed a k = if k % 2 = 0 then a (k / 2) else -a (k / 2) := by
  simp only [diffEmbed, sum_apply, smul_apply, sub_apply,
    Finsupp.single_apply, smul_eq_mul]
  by_cases hmem : k / 2 ∈ a.support
  · rw [Finset.sum_eq_single (k / 2)]
    · by_cases hev : k % 2 = 0
      · have h1 : 2 * (k / 2) = k := by omega
        simp [hev, h1]
      · have h1 : k ≠ 2 * (k / 2) := by omega
        have h2 : 2 * (k / 2) + 1 = k := by omega
        simp [hev, h1, h2]
    · intro i _ hne
      have h1 : k ≠ 2 * i := by omega
      have h2 : k ≠ 2 * i + 1 := by omega
      simp [h1, h2]
    · intro h; exact absurd hmem h
  · have ha0 : a (k / 2) = 0 := Finsupp.notMem_support_iff.1 hmem
    have hsum0 : ∑ i ∈ a.support,
        a i * ((if k = 2 * i then (1 : 𝕜) else 0) - if k = 2 * i + 1 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i ≠ k / 2 := fun h ↦ hmem (h ▸ hi)
      have h1 : k ≠ 2 * i := by omega
      have h2 : k ≠ 2 * i + 1 := by omega
      simp [h1, h2]
    rw [hsum0, ha0]
    simp

/-- `diffEmbed` maps `0` to `0`. -/
lemma diffEmbed_zero : diffEmbed (0 : ℕ →₀ 𝕜) = 0 := by
  ext k; simp [diffEmbed_apply]

/-- `diffEmbed` is additive. -/
lemma diffEmbed_add (a b : ℕ →₀ 𝕜) :
    diffEmbed (a + b) = diffEmbed a + diffEmbed b := by
  ext k; simp only [diffEmbed_apply, add_apply]; split_ifs <;> ring

/-- `diffEmbed` is `𝕜`-homogeneous. -/
lemma diffEmbed_smul (c : 𝕜) (a : ℕ →₀ 𝕜) :
    diffEmbed (c • a) = c • diffEmbed a := by
  ext k; simp only [diffEmbed_apply, smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Value of `diffEmbed` on a standard basis vector `e_i`: `e_{2i} - e_{2i+1}`. -/
lemma diffEmbed_single (i : ℕ) :
    diffEmbed (Finsupp.single i (1 : 𝕜)) =
      Finsupp.single (2 * i) (1 : 𝕜) - Finsupp.single (2 * i + 1) (1 : 𝕜) := by
  ext k
  simp only [diffEmbed_apply, sub_apply, Finsupp.single_apply]
  by_cases hev : k % 2 = 0
  · by_cases hi : k / 2 = i
    · subst hi
      have h1 : 2 * (k / 2) = k := by omega
      simp [hev, h1]
    · have h1 : k ≠ 2 * i := by omega
      have h2 : k ≠ 2 * i + 1 := by omega
      simp [hev, hi, h1, h2]
  · by_cases hi : k / 2 = i
    · subst hi
      have h1 : k ≠ 2 * (k / 2) := by omega
      have h2 : 2 * (k / 2) + 1 = k := by omega
      simp [hev, h1, h2]
    · have h1 : k ≠ 2 * i := by omega
      have h2 : k ≠ 2 * i + 1 := by omega
      simp [hev, hi, h1, h2]

/-- Support bound for `diffEmbed`: if `a.support ⊆ range n`, then
`(diffEmbed a).support ⊆ range (2 * n)`. -/
lemma diffEmbed_support_subset {n : ℕ} {a : ℕ →₀ 𝕜} (ha : a.support ⊆ range n) :
    (diffEmbed a).support ⊆ range (2 * n) := by
  intro k hk
  rw [Finsupp.mem_support_iff, diffEmbed_apply] at hk
  have ha_ne : a (k / 2) ≠ 0 := fun h0 ↦ hk (by simp [h0])
  have hlt : k / 2 < n := mem_range.1 (ha (Finsupp.mem_support_iff.2 ha_ne))
  rw [mem_range]; omega

/-- **Finite Ramsey approximate-spreading extraction (Brunel--Sucheston)**: for any norm bound
`C₀ ≥ 0`, tolerance `δ > 0`, and tuple length `m : ℕ`, there exists `N : ℕ` such that every
`C₀`-bounded tuple `x : Fin N → X` admits an order-preserving embedding `e : Fin m ↪o Fin N`
whose subtuple `x ∘ e` is `δ`-approximately spreading on all order-preserving sub-embeddings of
size `k ≤ m` with coefficients in the unit ball of `ℓ_∞^k(𝕜)`. -/
theorem exists_approx_spreading_tuple {C₀ δ : ℝ} (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (m : ℕ) :
    ∃ N : ℕ, ∀ (x : Fin N → X), (∀ i : Fin N, ‖x i‖ ≤ C₀) →
      ∃ e : Fin m ↪o Fin N,
        ∀ (k : ℕ), k ≤ m → ∀ (a : Fin k → 𝕜), (∀ r, ‖a r‖ ≤ 1) →
          ∀ (φ ψ : Fin k ↪o Fin m),
            |‖∑ r : Fin k, a r • x (e (φ r))‖ - ‖∑ r : Fin k, a r • x (e (ψ r))‖| ≤ δ := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun x _ ↦ ⟨OrderEmbedding.ofStrictMono id strictMono_id, fun k hk a _ φ ψ ↦ ?_⟩⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simpa using hδ.le
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  set step : ℝ := δ / 4
  have hstep_pos : 0 < step := by positivity
  set η : ℝ := δ / (4 * (m : ℝ) * (C₀ + 1))
  have hη_pos : 0 < η := by positivity
  let K : Set (Fin m → 𝕜) := Set.pi Set.univ (fun _ ↦ Metric.closedBall (0 : 𝕜) 1)
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦
    @isCompact_closedBall _ _ (FiniteDimensional.proper_rclike 𝕜 𝕜) 0 1
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1 hK_comp.totallyBounded η hη_pos
  let Net : Finset (Fin m → 𝕜) := ht_fin.toFinset
  set Q : ℕ := ⌈(m : ℝ) * C₀ / step⌉₊ + 3
  let ColType := Net → Fin Q
  let eCol : ColType ≃ Fin (Fintype.card ColType) := Fintype.equivFin ColType
  obtain ⟨N, hN⟩ := ramsey_fin m (Fintype.card ColType) (2 * m)
  refine ⟨N, fun x hx_norm ↦ ?_⟩
  let f_raw : Finset (Fin N) → ColType := fun s b ↦
    if hs : s.card = m then
      let e := s.orderEmbOfFin hs
      ⟨min (Q - 1) ⌊‖∑ r : Fin m, b.val r • x (e r)‖ / step⌋₊, by omega⟩
    else ⟨0, by omega⟩
  obtain ⟨H, col, hH_card, hH_mono⟩ := hN (fun s ↦ eCol (f_raw s))
  let eH : Fin (2 * m) ↪o Fin N := H.orderEmbOfFin hH_card
  let e : Fin m ↪o Fin N :=
    OrderEmbedding.ofStrictMono (fun i ↦ eH ⟨i.val, by omega⟩) (fun _ _ h ↦ eH.strictMono h)
  let y : Fin m → X := fun i ↦ x (e i)
  refine ⟨e, fun k hk a ha φ ψ ↦ ?_⟩
  have hpad (θ : Fin k ↪o Fin m) :
      ∃ (S : Finset (Fin N)) (hS : S.card = m), S ⊆ H ∧
        ∀ r : Fin k, S.orderEmbOfFin hS ⟨r.val, by omega⟩ = eH ⟨(θ r).val, by omega⟩ := by
    let gfun : Fin m → Fin N :=
      fun i ↦ if hi : i.val < k then eH ⟨(θ ⟨i.val, hi⟩).val, by omega⟩
        else eH ⟨m + (i.val - k), by omega⟩
    have hg_mono : StrictMono gfun := fun i₁ i₂ hlt ↦ by
      dsimp [gfun]
      split_ifs with h1 h2 h2
      · exact eH.strictMono (Fin.mk_lt_mk.2 (θ.strictMono (Fin.mk_lt_mk.2 hlt)))
      · exact eH.strictMono (Fin.mk_lt_mk.2 (by
          have := (θ ⟨i₁.val, h1⟩).isLt; omega))
      · omega
      · exact eH.strictMono (Fin.mk_lt_mk.2 (by omega))
    let g : Fin m ↪o Fin N := OrderEmbedding.ofStrictMono gfun hg_mono
    let S : Finset (Fin N) := (univ : Finset (Fin m)).map g.toEmbedding
    have hS_card : S.card = m := by simp [S]
    have hS_sub : S ⊆ H := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hz
      change gfun i ∈ H
      dsimp [gfun]
      split_ifs <;> exact orderEmbOfFin_mem H hH_card _
    have heq_emb : (S.orderEmbOfFin hS_card : Fin m → Fin N) = g :=
      (Finset.orderEmbOfFin_unique hS_card
        (fun i ↦ Finset.mem_map.2 ⟨i, mem_univ i, rfl⟩) g.strictMono).symm
    refine ⟨S, hS_card, hS_sub, fun r ↦ ?_⟩
    have hval := congrFun heq_emb ⟨r.val, by omega⟩
    rw [hval]
    change gfun ⟨r.val, by omega⟩ = _
    simp [gfun, r.isLt]
  obtain ⟨S₁, hS₁, hS₁H, hS₁_emb⟩ := hpad φ
  obtain ⟨S₂, hS₂, hS₂H, hS₂_emb⟩ := hpad ψ
  let apad : Fin m → 𝕜 := fun i ↦ if hi : i.val < k then a ⟨i.val, hi⟩ else 0
  have hapad_mem : apad ∈ K := by
    intro i _
    simp only [Metric.mem_closedBall, dist_zero_right, apad]
    split_ifs with hi
    · exact ha _
    · simp
  have hcov := ht_cov hapad_mem
  simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at hcov
  obtain ⟨b, hbt, hbu⟩ := hcov
  have hbNet : b ∈ Net := ht_fin.mem_toFinset.2 hbt
  have hb_norm : ∀ i : Fin m, ‖b i‖ ≤ 1 + η := fun i ↦ by
    have h1 : ‖apad i - b i‖ ≤ η := (norm_le_pi_norm (apad - b) i).trans hbu.le
    have h2 : ‖apad i‖ ≤ 1 := by
      have := hapad_mem i (Set.mem_univ i)
      simpa [Metric.mem_closedBall] using this
    have h3 : ‖b i‖ - ‖apad i‖ ≤ ‖b i - apad i‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at h3
    linarith
  have hcol_eq : f_raw S₁ ⟨b, hbNet⟩ = f_raw S₂ ⟨b, hbNet⟩ := by
    have h1 : eCol (f_raw S₁) = col := hH_mono S₁ hS₁H hS₁
    have h2 : eCol (f_raw S₂) = col := hH_mono S₂ hS₂H hS₂
    exact congrFun (eCol.injective (h1.trans h2.symm)) ⟨b, hbNet⟩
  have hval_eq := congrArg Fin.val hcol_eq
  simp only [f_raw, hS₁, hS₂, ↓reduceDIte] at hval_eq
  have hη_le : (m : ℝ) * η * C₀ ≤ step := by
    dsimp [η, step]
    have hpos1 : (0 : ℝ) < 4 * (m : ℝ) * (C₀ + 1) := by positivity
    rw [show (m : ℝ) * (δ / (4 * (m : ℝ) * (C₀ + 1))) * C₀ =
        (δ * (m : ℝ) * C₀) / (4 * (m : ℝ) * (C₀ + 1)) by ring,
      div_le_iff₀ hpos1]
    nlinarith
  have hbound (S : Finset (Fin N)) (hS : S.card = m) :
      ⌊‖∑ r : Fin m, b r • x (S.orderEmbOfFin hS r)‖ / step⌋₊ < Q - 1 := by
    have hsum_le : ‖∑ r : Fin m, b r • x (S.orderEmbOfFin hS r)‖ ≤ (m : ℝ) * (1 + η) * C₀ := by
      calc ‖∑ r : Fin m, b r • x (S.orderEmbOfFin hS r)‖
          ≤ ∑ r : Fin m, ‖b r • x (S.orderEmbOfFin hS r)‖ := norm_sum_le _ _
        _ ≤ ∑ _r : Fin m, (1 + η) * C₀ := sum_le_sum fun r _ ↦ by
              rw [norm_smul]
              exact mul_le_mul (hb_norm r) (hx_norm _) (norm_nonneg _) (by positivity)
        _ = (m : ℝ) * (1 + η) * C₀ := by simp [mul_assoc]
    have hdiv_le : ‖∑ r : Fin m, b r • x (S.orderEmbOfFin hS r)‖ / step ≤
        (m : ℝ) * C₀ / step + 1 := by
      rw [div_le_iff₀ hstep_pos]
      have hmul : ((m : ℝ) * C₀ / step + 1) * step = (m : ℝ) * C₀ + step := by
        field_simp [hstep_pos.ne']
      linarith
    have hQnat : Q - 1 = ⌈(m : ℝ) * C₀ / step⌉₊ + 2 := rfl
    have hQreal : ((Q - 1 : ℕ) : ℝ) = (⌈(m : ℝ) * C₀ / step⌉₊ : ℝ) + 2 := by
      rw [hQnat]; push_cast; rfl
    have hlt : ‖∑ r : Fin m, b r • x (S.orderEmbOfFin hS r)‖ / step < ((Q - 1 : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil ((m : ℝ) * C₀ / step)
      linarith
    exact (Nat.floor_lt (div_nonneg (norm_nonneg _) hstep_pos.le)).2 hlt
  rw [min_eq_right (hbound S₁ hS₁).le, min_eq_right (hbound S₂ hS₂).le] at hval_eq
  have hquant : |‖∑ r : Fin m, b r • x (S₁.orderEmbOfFin hS₁ r)‖ -
      ‖∑ r : Fin m, b r • x (S₂.orderEmbOfFin hS₂ r)‖| ≤ step := by
    set u₁ := ‖∑ r : Fin m, b r • x (S₁.orderEmbOfFin hS₁ r)‖
    set u₂ := ‖∑ r : Fin m, b r • x (S₂.orderEmbOfFin hS₂ r)‖
    have hu₁ : 0 ≤ u₁ / step := div_nonneg (norm_nonneg _) hstep_pos.le
    have hu₂ : 0 ≤ u₂ / step := div_nonneg (norm_nonneg _) hstep_pos.le
    have hfl₁ := Nat.floor_le hu₁
    have hlt₁ := Nat.lt_floor_add_one (u₁ / step)
    have hfl₂ := Nat.floor_le hu₂
    have hlt₂ := Nat.lt_floor_add_one (u₂ / step)
    rw [hval_eq] at hfl₁ hlt₁
    have habs : |u₁ / step - u₂ / step| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos hstep_pos, div_le_one hstep_pos] at habs
    exact habs
  have hsum_eq (θ : Fin k ↪o Fin m) (S : Finset (Fin N)) (hS : S.card = m)
      (hemb : ∀ r : Fin k, S.orderEmbOfFin hS ⟨r.val, by omega⟩ = eH ⟨(θ r).val, by omega⟩) :
      ∑ r : Fin k, a r • y (θ r) = ∑ r : Fin m, apad r • x (S.orderEmbOfFin hS r) := by
    have hsplit : ∑ r : Fin m, apad r • x (S.orderEmbOfFin hS r) =
        ∑ r ∈ univ.filter (fun r : Fin m ↦ r.val < k),
          apad r • x (S.orderEmbOfFin hS r) := by
      symm
      refine Finset.sum_subset (filter_subset _ _) fun r _ hr ↦ ?_
      have hnot : ¬r.val < k := fun hlt ↦ hr (mem_filter.2 ⟨mem_univ _, hlt⟩)
      simp [apad, hnot]
    rw [hsplit]
    refine Finset.sum_bij (fun r _ ↦ (⟨r.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro r _; exact mem_filter.2 ⟨mem_univ _, r.isLt⟩
    · intro r₁ _ r₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      have hik : i.val < k := (mem_filter.1 hi).2
      exact ⟨⟨i.val, hik⟩, mem_univ _, Fin.ext rfl⟩
    · intro r _
      simp only [apad, r.isLt, ↓reduceDIte, hemb r, y, e]
      rfl
  have hnet_diff (S : Finset (Fin N)) (hS : S.card = m) :
      |‖∑ r : Fin m, apad r • x (S.orderEmbOfFin hS r)‖ -
        ‖∑ r : Fin m, b r • x (S.orderEmbOfFin hS r)‖| ≤ step := by
    calc |‖∑ r : Fin m, apad r • x (S.orderEmbOfFin hS r)‖ -
          ‖∑ r : Fin m, b r • x (S.orderEmbOfFin hS r)‖|
        ≤ ‖(∑ r : Fin m, apad r • x (S.orderEmbOfFin hS r)) -
            (∑ r : Fin m, b r • x (S.orderEmbOfFin hS r))‖ := abs_norm_sub_norm_le _ _
      _ = ‖∑ r : Fin m, (apad r - b r) • x (S.orderEmbOfFin hS r)‖ := by
            refine congrArg norm ?_
            rw [← Finset.sum_sub_distrib]
            exact sum_congr rfl fun r _ ↦ (sub_smul _ _ _).symm
      _ ≤ ∑ r : Fin m, ‖(apad r - b r) • x (S.orderEmbOfFin hS r)‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin m, η * C₀ := sum_le_sum fun r _ ↦ by
            rw [norm_smul]
            exact mul_le_mul ((norm_le_pi_norm (apad - b) r).trans hbu.le) (hx_norm _)
              (norm_nonneg _) hη_pos.le
      _ = (m : ℝ) * η * C₀ := by simp [mul_assoc]
      _ ≤ step := hη_le
  change |‖∑ r : Fin k, a r • y (φ r)‖ - ‖∑ r : Fin k, a r • y (ψ r)‖| ≤ δ
  rw [hsum_eq φ S₁ hS₁ hS₁_emb, hsum_eq ψ S₂ hS₂ hS₂_emb]
  have h1 := hnet_diff S₁ hS₁
  have h2 := hnet_diff S₂ hS₂
  have h3 : 3 * step ≤ δ := by dsimp [step]; linarith
  have htri := abs_sub_le
    ‖∑ r : Fin m, apad r • x (S₁.orderEmbOfFin hS₁ r)‖
    ‖∑ r : Fin m, b r • x (S₁.orderEmbOfFin hS₁ r)‖
    ‖∑ r : Fin m, apad r • x (S₂.orderEmbOfFin hS₂ r)‖
  have htri2 := abs_sub_le
    ‖∑ r : Fin m, b r • x (S₁.orderEmbOfFin hS₁ r)‖
    ‖∑ r : Fin m, b r • x (S₂.orderEmbOfFin hS₂ r)‖
    ‖∑ r : Fin m, apad r • x (S₂.orderEmbOfFin hS₂ r)‖
  rw [abs_sub_comm ‖∑ r : Fin m, b r • x (S₂.orderEmbOfFin hS₂ r)‖] at htri2
  linarith

/-- Positivity of `ν₀ (e₀ - e₁)` for a spreading seminorm `ν₀` whenever some `n`-term Rademacher
second moment is strictly smaller than `√n * ν₀ (e₀)`. -/
theorem diff_seminorm_pos_of_rademacher_lt {ν₀ : (ℕ →₀ 𝕜) → ℝ}
    (hν_tri : ∀ a b, ν₀ (a + b) ≤ ν₀ a + ν₀ b)
    (hν_smul : ∀ (c : 𝕜) a, ν₀ (c • a) = ‖c‖ * ν₀ a)
    (hν_spread : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ a, ν₀ (a.mapDomain φ) = ν₀ a)
    {n : ℕ}
    (hν_lt :
      Real.sqrt (𝔼 δ : Fin n → ZMod 2,
        ν₀ (∑ i : Fin n, rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) ^ 2) <
      Real.sqrt (n : ℝ) * ν₀ (Finsupp.single 0 (1 : 𝕜))) :
    0 < ν₀ (Finsupp.single 0 (1 : 𝕜) - Finsupp.single 1 (1 : 𝕜)) := by
  have hν_zero : ν₀ 0 = 0 := by
    have := hν_smul 0 0
    simpa using this
  have hν_neg (a : ℕ →₀ 𝕜) : ν₀ (-a) = ν₀ a := by
    have : -a = (-1 : 𝕜) • a := by simp
    rw [this, hν_smul, norm_neg, norm_one, one_mul]
  have hν_nonneg (a : ℕ →₀ 𝕜) : 0 ≤ ν₀ a := by
    have h1 := hν_tri a (-a)
    rw [add_neg_cancel, hν_zero, hν_neg] at h1
    linarith
  have hν_sum_le : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → (ℕ →₀ 𝕜)),
      ν₀ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν₀ (f i) := by
    intro ι _ s f
    induction s using Finset.induction_on with
    | empty => simp [hν_zero]
    | insert x s hx ih =>
      rw [sum_insert hx, sum_insert hx]
      exact (hν_tri _ _).trans (add_le_add le_rfl ih)
  by_contra! hle0
  have hc₀_zero : ν₀ (Finsupp.single 0 (1 : 𝕜) - Finsupp.single 1 (1 : 𝕜)) = 0 :=
    le_antisymm hle0 (hν_nonneg _)
  have hdiff0 (i : ℕ) : ν₀ (Finsupp.single i (1 : 𝕜) - Finsupp.single 0 (1 : 𝕜)) = 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hν_zero]
    · let φ : ℕ → ℕ := fun k ↦ if k = 0 then 0 else k + i - 1
      have hφ : StrictMono φ := fun a b hab ↦ by dsimp [φ]; split_ifs <;> omega
      have hmap : (Finsupp.single 0 (1 : 𝕜) - Finsupp.single 1 (1 : 𝕜)).mapDomain φ =
          Finsupp.single 0 (1 : 𝕜) - Finsupp.single i (1 : 𝕜) := by
        rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
        simp [φ]
      have h1 : ν₀ (Finsupp.single 0 (1 : 𝕜) - Finsupp.single i (1 : 𝕜)) = 0 := by
        rw [← hmap, hν_spread hφ]; exact hc₀_zero
      rw [← neg_sub, hν_neg]; exact h1
  have heq_rad (δ : Fin n → ZMod 2) :
      ν₀ (∑ i : Fin n, rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) =
        |∑ i : Fin n, rademacherChar ℝ (δ i)| * ν₀ (Finsupp.single 0 (1 : 𝕜)) := by
    set u := ∑ i : Fin n, rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)
    set v := (∑ i : Fin n, rademacherChar 𝕜 (δ i)) • Finsupp.single 0 (1 : 𝕜)
    have hsub : ν₀ (u - v) = 0 := by
      have hdecomp : u - v = ∑ i : Fin n,
          rademacherChar 𝕜 (δ i) •
            (Finsupp.single (i : ℕ) (1 : 𝕜) - Finsupp.single 0 (1 : 𝕜)) := by
        dsimp [u, v]
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
      have hle : ν₀ (u - v) ≤ 0 := by
        rw [hdecomp]
        refine (hν_sum_le _ _).trans ?_
        have hz : ∑ i : Fin n,
            ν₀ (rademacherChar 𝕜 (δ i) •
              (Finsupp.single (i : ℕ) (1 : 𝕜) - Finsupp.single 0 (1 : 𝕜))) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hν_smul, hdiff0 i.val, mul_zero]
        exact hz.le
      exact le_antisymm hle (hν_nonneg _)
    have huv : ν₀ u = ν₀ v := by
      have h1 := hν_tri (u - v) v
      rw [sub_add_cancel, hsub, zero_add] at h1
      have h2 := hν_tri (v - u) u
      rw [sub_add_cancel, ← neg_sub u v, hν_neg, hsub, zero_add] at h2
      linarith
    rw [huv]
    dsimp [v]
    rw [hν_smul]
    congr 1
    have hcast : ∑ i : Fin n, rademacherChar 𝕜 (δ i) =
        ((∑ i : Fin n, rademacherChar ℝ (δ i) : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [rademacherChar_apply, rademacherChar_apply]
      split_ifs <;> simp
    rw [hcast, RCLike.norm_ofReal]
  simp_rw [heq_rad, mul_pow, sq_abs] at hν_lt
  rw [← expect_mul, expect_rademacher_sum_sq, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (hν_nonneg _)] at hν_lt
  exact lt_irrefl _ hν_lt

/-- Positivity of `ν₀ (e₀ - e₁)` for a spreading seminorm `ν₀` with `0 < ν₀ (e₀)` whose Rademacher
second moments along a sequence of positive lengths `n j` satisfy sub-Euclidean growth
`o(√(n j))`. -/
theorem diff_seminorm_pos {ν₀ : (ℕ →₀ 𝕜) → ℝ}
    (hν_tri : ∀ a b, ν₀ (a + b) ≤ ν₀ a + ν₀ b)
    (hν_smul : ∀ (c : 𝕜) a, ν₀ (c • a) = ‖c‖ * ν₀ a)
    (hν_spread : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ a, ν₀ (a.mapDomain φ) = ν₀ a)
    (hν_pos : 0 < ν₀ (Finsupp.single 0 (1 : 𝕜)))
    {n : ℕ → ℕ} (hn : ∀ j, 0 < n j)
    (hν_rad : Tendsto (fun j : ℕ ↦
      Real.sqrt (𝔼 δ : Fin (n j) → ZMod 2,
        ν₀ (∑ i : Fin (n j), rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) ^ 2) /
      Real.sqrt ((n j : ℕ) : ℝ)) atTop (𝓝 0)) :
    0 < ν₀ (Finsupp.single 0 (1 : 𝕜) - Finsupp.single 1 (1 : 𝕜)) := by
  obtain ⟨j, hj⟩ := (hν_rad.eventually (gt_mem_nhds hν_pos)).exists
  have hsq_pos : 0 < Real.sqrt ((n j : ℕ) : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hn j))
  exact diff_seminorm_pos_of_rademacher_lt hν_tri hν_smul hν_spread
    (by rwa [div_lt_iff₀ hsq_pos, mul_comm] at hj)

/-- Spreading invariance of the difference seminorm `a ↦ ν₀ (diffEmbed a)`. -/
lemma diff_spread_eq {ν₀ : (ℕ →₀ 𝕜) → ℝ}
    (hν_spread : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ a, ν₀ (a.mapDomain φ) = ν₀ a)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (a : ℕ →₀ 𝕜) :
    ν₀ (diffEmbed (a.mapDomain φ)) = ν₀ (diffEmbed a) := by
  let ψ : ℕ → ℕ := fun k ↦ 2 * φ (k / 2) + k % 2
  have hψ : StrictMono ψ := fun k₁ k₂ hlt ↦ by
    dsimp [ψ]
    have hq : k₁ / 2 ≤ k₂ / 2 := Nat.div_le_div_right hlt.le
    rcases eq_or_lt_of_le hq with heq | hqlt
    · rw [heq]; omega
    · have := hφ hqlt; omega
  have hmap : (diffEmbed a).mapDomain ψ = diffEmbed (a.mapDomain φ) := by
    ext k
    rw [diffEmbed_apply]
    by_cases hmem : ∃ i, φ i = k / 2
    · obtain ⟨i, hi⟩ := hmem
      have h1 : (2 * i + k % 2) % 2 = k % 2 := by omega
      have h2 : (2 * i + k % 2) / 2 = i := by omega
      have hk_eq : ψ (2 * i + k % 2) = k := by dsimp [ψ]; rw [h2, h1, hi]; omega
      rw [← hk_eq, Finsupp.mapDomain_apply_of_injective hψ.injective, diffEmbed_apply, hk_eq,
        ← hi, Finsupp.mapDomain_apply_of_injective hφ.injective, h1, h2]
    · have hnotψ : k ∉ Set.range ψ := by
        rintro ⟨j, hj⟩
        exact hmem ⟨j / 2, by dsimp [ψ] at hj; omega⟩
      have hnotφ : k / 2 ∉ Set.range φ := by rintro ⟨i, hi⟩; exact hmem ⟨i, hi⟩
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnotψ,
        Finsupp.mapDomain_of_notMem_range _ _ hnotφ]
      simp
  rw [← hmap, hν_spread hψ]

/-- **Brunel--Sucheston suppression `1`-unconditionality**: for any spreading seminorm `ν₀` on
`ℕ →₀ 𝕜`, the pulled-back difference seminorm `a ↦ ν₀ (diffEmbed a)` is suppression
`1`-unconditional, i.e., `ν₀ (diffEmbed (a.filter (· ∈ S))) ≤ ν₀ (diffEmbed a)` for every finite
index set `S : Finset ℕ`. -/
theorem diff_suppression_uncond {ν₀ : (ℕ →₀ 𝕜) → ℝ}
    (hν_tri : ∀ a b, ν₀ (a + b) ≤ ν₀ a + ν₀ b)
    (hν_smul : ∀ (c : 𝕜) a, ν₀ (c • a) = ‖c‖ * ν₀ a)
    (hν_spread : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ a, ν₀ (a.mapDomain φ) = ν₀ a)
    (S : Finset ℕ) (a : ℕ →₀ 𝕜) :
    ν₀ (diffEmbed (a.filter (· ∈ S))) ≤ ν₀ (diffEmbed a) := by
  have hν_zero : ν₀ 0 = 0 := by
    have := hν_smul 0 0
    simpa using this
  have hν_neg (u : ℕ →₀ 𝕜) : ν₀ (-u) = ν₀ u := by
    have : -u = (-1 : 𝕜) • u := by simp
    rw [this, hν_smul, norm_neg, norm_one, one_mul]
  have hν_single (k : ℕ) : ν₀ (Finsupp.single k (1 : 𝕜)) = ν₀ (Finsupp.single 0 (1 : 𝕜)) := by
    have hmap : (Finsupp.single 0 (1 : 𝕜)).mapDomain (fun n ↦ n + k) =
        Finsupp.single k (1 : 𝕜) := by
      rw [Finsupp.mapDomain_single]; simp
    rw [← hmap, hν_spread (fun _ _ h ↦ by omega)]
  set C₀ : ℝ := max (ν₀ (Finsupp.single 0 (1 : 𝕜))) 1
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hν_sum_le : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → (ℕ →₀ 𝕜)),
      ν₀ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν₀ (f i) := by
    intro ι _ s f
    induction s using Finset.induction_on with
    | empty => simp [hν_zero]
    | insert x s hx ih =>
      rw [sum_insert hx, sum_insert hx]
      exact (hν_tri _ _).trans (add_le_add le_rfl ih)
  have hdiff_erase (k₀ : ℕ) (b : ℕ →₀ 𝕜) :
      ν₀ (diffEmbed (b.erase k₀)) ≤ ν₀ (diffEmbed b) := by
    have htele_all (M : ℕ) (hM : 1 ≤ M) :
        ∑ r ∈ range M,
          (Finsupp.single (2 * k₀ + r) (1 : 𝕜) - Finsupp.single (2 * k₀ + r + 1) (1 : 𝕜)) =
        Finsupp.single (2 * k₀) (1 : 𝕜) - Finsupp.single (2 * k₀ + M) (1 : 𝕜) := by
      induction M with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hm'
        · simp
        · rw [sum_range_succ, ih hm']
          abel
    have hstep (M : ℕ) (hM : 1 ≤ M) :
        ν₀ (diffEmbed (b.erase k₀)) ≤
          ν₀ (diffEmbed b) + (M : ℝ)⁻¹ * ‖b k₀‖ * (2 * C₀) := by
      have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
      let ψ (r : ℕ) (k : ℕ) : ℕ :=
        if k < 2 * k₀ then k
        else if k = 2 * k₀ then 2 * k₀ + r
        else if k = 2 * k₀ + 1 then 2 * k₀ + r + 1
        else k + M
      have hψ_mono (r : ℕ) (hr : r < M) : StrictMono (ψ r) := fun j₁ j₂ hlt ↦ by
        dsimp [ψ]; split_ifs <;> omega
      have hshift (r : ℕ) :
          (diffEmbed b).mapDomain (ψ r) =
            (diffEmbed (b.erase k₀)).mapDomain (ψ 0) +
              b k₀ • (Finsupp.single (2 * k₀ + r) (1 : 𝕜) -
                Finsupp.single (2 * k₀ + r + 1) (1 : 𝕜)) := by
        have hsplit_b : b = b.erase k₀ + b k₀ • Finsupp.single k₀ (1 : 𝕜) := by
          ext i
          simp only [add_apply, Finsupp.erase_apply, smul_apply,
            Finsupp.single_apply, smul_eq_mul]
          by_cases h : i = k₀
          · subst h; simp
          · simp [h]
        have hagree : (diffEmbed (b.erase k₀)).mapDomain (ψ r) =
            (diffEmbed (b.erase k₀)).mapDomain (ψ 0) := by
          refine Finsupp.mapDomain_congr rfl fun j hj ↦ ?_
          rw [Finsupp.mem_support_iff, diffEmbed_apply] at hj
          have hne : j / 2 ≠ k₀ := fun heq ↦ by
            have h0 : (b.erase k₀) (j / 2) = 0 := by rw [heq]; simp
            exact hj (by simp [h0])
          dsimp [ψ]
          split_ifs <;> omega
        conv_lhs => rw [hsplit_b, diffEmbed_add, diffEmbed_smul, diffEmbed_single,
          Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_sub,
          Finsupp.mapDomain_single, Finsupp.mapDomain_single, hagree]
        congr 2
        have h1 : ψ r (2 * k₀) = 2 * k₀ + r := by dsimp [ψ]; split_ifs <;> omega
        have h2 : ψ r (2 * k₀ + 1) = 2 * k₀ + r + 1 := by dsimp [ψ]; split_ifs <;> omega
        rw [h1, h2]
      have htele := htele_all M hM
      have havg : ((M : ℝ) : 𝕜)⁻¹ • ∑ r ∈ range M, (diffEmbed b).mapDomain (ψ r) =
          (diffEmbed (b.erase k₀)).mapDomain (ψ 0) +
            (((M : ℝ) : 𝕜)⁻¹ * b k₀) •
              (Finsupp.single (2 * k₀) (1 : 𝕜) - Finsupp.single (2 * k₀ + M) (1 : 𝕜)) := by
        simp_rw [hshift]
        have hM1 : ((M : ℝ) : 𝕜)⁻¹ * (M : 𝕜) = 1 := by
          rw [RCLike.ofReal_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega))]
        rw [Finset.sum_add_distrib, Finset.sum_const, card_range,
          ← Nat.cast_smul_eq_nsmul 𝕜 M, ← Finset.smul_sum, htele, smul_add, smul_smul,
          smul_smul, hM1, one_smul]
      have hν_avg_le : ν₀ (((M : ℝ) : 𝕜)⁻¹ • ∑ r ∈ range M, (diffEmbed b).mapDomain (ψ r)) ≤
          ν₀ (diffEmbed b) := by
        rw [hν_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hMr]
        calc (M : ℝ)⁻¹ * ν₀ (∑ r ∈ range M, (diffEmbed b).mapDomain (ψ r))
            ≤ (M : ℝ)⁻¹ * ∑ r ∈ range M, ν₀ ((diffEmbed b).mapDomain (ψ r)) :=
                mul_le_mul_of_nonneg_left (hν_sum_le _ _) (inv_nonneg.2 hMr.le)
          _ = (M : ℝ)⁻¹ * ∑ _r ∈ range M, ν₀ (diffEmbed b) := by
                congr 1
                exact sum_congr rfl fun r hr ↦ hν_spread (hψ_mono r (mem_range.1 hr)) _
          _ = ν₀ (diffEmbed b) := by
                rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ hMr.ne', one_mul]
      have hν_err : ν₀ ((((M : ℝ) : 𝕜)⁻¹ * b k₀) •
          (Finsupp.single (2 * k₀) (1 : 𝕜) - Finsupp.single (2 * k₀ + M) (1 : 𝕜))) ≤
          (M : ℝ)⁻¹ * ‖b k₀‖ * (2 * C₀) := by
        rw [hν_smul, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hMr]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := hν_tri (Finsupp.single (2 * k₀) (1 : 𝕜)) (-Finsupp.single (2 * k₀ + M) (1 : 𝕜))
        rw [← sub_eq_add_neg, hν_neg] at h1
        have hb1 : ν₀ (Finsupp.single (2 * k₀) (1 : 𝕜)) ≤ C₀ :=
          (hν_single (2 * k₀)).le.trans (le_max_left _ _)
        have hb2 : ν₀ (Finsupp.single (2 * k₀ + M) (1 : 𝕜)) ≤ C₀ :=
          (hν_single (2 * k₀ + M)).le.trans (le_max_left _ _)
        linarith
      have hν_er : ν₀ ((diffEmbed (b.erase k₀)).mapDomain (ψ 0)) =
          ν₀ (diffEmbed (b.erase k₀)) := hν_spread (hψ_mono 0 hM) _
      have hsub := hν_tri
        (((M : ℝ) : 𝕜)⁻¹ • ∑ r ∈ range M, (diffEmbed b).mapDomain (ψ r))
        (-((((M : ℝ) : 𝕜)⁻¹ * b k₀) •
          (Finsupp.single (2 * k₀) (1 : 𝕜) - Finsupp.single (2 * k₀ + M) (1 : 𝕜))))
      have hadd_eq : ((M : ℝ) : 𝕜)⁻¹ • ∑ r ∈ range M, (diffEmbed b).mapDomain (ψ r) +
          -((((M : ℝ) : 𝕜)⁻¹ * b k₀) •
            (Finsupp.single (2 * k₀) (1 : 𝕜) - Finsupp.single (2 * k₀ + M) (1 : 𝕜))) =
          (diffEmbed (b.erase k₀)).mapDomain (ψ 0) := by
        rw [havg, add_neg_cancel_right]
      rw [hadd_eq, hν_er, hν_neg] at hsub
      linarith
    by_contra! hlt
    set δ := ν₀ (diffEmbed (b.erase k₀)) - ν₀ (diffEmbed b)
    have hδ : 0 < δ := sub_pos.2 hlt
    obtain ⟨M, hM⟩ := exists_nat_gt ((‖b k₀‖ * (2 * C₀) + 1) / δ)
    have hM1 : 1 ≤ M := by
      have : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (by positivity) hM
      exact Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at this
    have h1 := hstep M hM1
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM1
    have h2 : (M : ℝ)⁻¹ * ‖b k₀‖ * (2 * C₀) < δ := by
      rw [show (M : ℝ)⁻¹ * ‖b k₀‖ * (2 * C₀) = (‖b k₀‖ * (2 * C₀)) / (M : ℝ) by ring,
        div_lt_iff₀ hMpos]
      have h3 := (div_lt_iff₀ hδ).1 hM
      linarith
    linarith
  suffices h : ∀ (T : Finset ℕ) (b : ℕ →₀ 𝕜),
      ν₀ (diffEmbed (b.filter (· ∉ T))) ≤ ν₀ (diffEmbed b) by
    have heq : a.filter (· ∈ S) = a.filter (· ∉ (a.support \ S)) := by
      ext i
      simp only [Finsupp.filter_apply, Finset.mem_sdiff]
      by_cases hi : i ∈ S
      · simp [hi]
      · by_cases hs : i ∈ a.support
        · simp [hi, hs]
        · simp [hi, hs, Finsupp.notMem_support_iff.1 hs]
    rw [heq]; exact h (a.support \ S) a
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro b
    have heq : b.filter (· ∉ (∅ : Finset ℕ)) = b := by ext i; simp
    rw [heq]
  | insert k₀ T hk₀ ih =>
    intro b
    have heq : b.filter (· ∉ insert k₀ T) = (b.erase k₀).filter (· ∉ T) := by
      ext i
      simp only [Finsupp.filter_apply, Finsupp.erase_apply, mem_insert, not_or]
      by_cases h1 : i = k₀
      · subst h1; simp
      · simp [h1]
    rw [heq]
    exact (ih (b.erase k₀)).trans (hdiff_erase k₀ b)

/-- **Brunel--Sucheston spreading-model extraction from failure of finite cotype**: if a nontrivial
`𝕜`-normed space `X` has no Rademacher cotype `r < q₀` (with `2 < q₀`), then for every `ε > 0`
with `2 * ε < 1 / 2 - 1 / q₀`, there exist a spreading norm `μ₀ : SpreadingNorm 𝕜` finitely
representable in `X` and a constant `C > 0` such that
`μ₀ (constBlock 𝕜 m) ≤ C * m ^ (1 / q₀ + 2 * ε)` for all `m ≥ 1`. -/
theorem exists_spreadingNorm_of_no_cotype [Nontrivial X]
    {q₀ ε : ℝ} (hq₀ : 2 < q₀) (hε0 : 0 < ε) (hε : 2 * ε < 1 / 2 - 1 / q₀)
    (hno : ∀ r : ℝ, 2 ≤ r → r < q₀ → ¬∃ C : ℝ≥0, HasCotype X (ENNReal.ofReal r) C) :
    ∃ (μ₀ : SpreadingNorm 𝕜) (C : ℝ), 0 < C ∧ μ₀.FinRepIn X ∧
      ∀ m : ℕ, 1 ≤ m → μ₀ (constBlock 𝕜 m) ≤ C * (m : ℝ) ^ (1 / q₀ + 2 * ε) := by
  classical
  have : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hε1 : ε < 1 / 2 - 1 / q₀ := by linarith
  obtain ⟨C₀, C₁, hC₀, hC₁, htuples⟩ :=
    @exists_uniform_rademacher_tuple_of_no_cotype X _ (NormedSpace.restrictScalars ℝ 𝕜 X) _
      q₀ ε hq₀ hε0 hε1 hno
  have hy_ex : ∀ m : ℕ, ∃ y : Fin (m + 1) → X,
      (∀ i, (1 / 2 : ℝ) ≤ ‖y i‖ ∧ ‖y i‖ ≤ C₀) ∧
      (∀ j : ℕ, 2 ^ j ≤ m + 1 → ∀ S : Finset (Fin (m + 1)), S.card = 2 ^ j →
        rademacherSecondMoment (fun i : S ↦ y i.val) ≤
          C₁ * ((2 ^ j : ℕ) : ℝ) ^ (1 / q₀ + 2 * ε)) ∧
      (∀ (k : ℕ), k ≤ m + 1 → ∀ (a : Fin k → 𝕜), (∀ r, ‖a r‖ ≤ 1) →
        ∀ (φ ψ : Fin k ↪o Fin (m + 1)),
          |‖∑ r : Fin k, a r • y (φ r)‖ - ‖∑ r : Fin k, a r • y (ψ r)‖| ≤
            1 / ((m + 1 : ℕ) : ℝ)) := by
    intro m
    obtain ⟨N, hN⟩ := exists_approx_spreading_tuple (𝕜 := 𝕜) (X := X) hC₀.le
      (by positivity : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ)) (m + 1)
    obtain ⟨x, hx_norm, hx_rad⟩ := htuples N (m + 2)
    obtain ⟨e, he⟩ := hN x (fun i ↦ (hx_norm i).2)
    refine ⟨fun i ↦ x (e i), fun i ↦ hx_norm (e i), ?_, he⟩
    intro j hj S hScard
    have hj_lt : j < m + 2 := by
      have h1 : j < 2 ^ j := Nat.lt_two_pow_self
      omega
    let S' : Finset (Fin N) := S.map e.toEmbedding
    have hS'_card : S'.card = 2 ^ j := by rw [card_map, hScard]
    let eS : S ≃ S' :=
      { toFun := fun i ↦ ⟨e i.val, Finset.mem_map.2 ⟨i.val, i.property, rfl⟩⟩
        invFun := fun i ↦ ⟨Classical.choose (Finset.mem_map.1 i.property),
          (Classical.choose_spec (Finset.mem_map.1 i.property)).1⟩
        left_inv := fun i ↦ Subtype.ext (e.injective
          (Classical.choose_spec (Finset.mem_map.1 (Finset.mem_map.2 ⟨i.val, i.property, rfl⟩))).2)
        right_inv := fun i ↦ Subtype.ext (Classical.choose_spec (Finset.mem_map.1 i.property)).2 }
    have hrad_eq : rademacherSecondMoment (fun i : S ↦ x (e i.val)) =
        rademacherSecondMoment (fun i : S' ↦ x i.val) := by
      rw [← steinhausSecondMoment_rademacherChar (𝕜 := ℝ),
        ← steinhausSecondMoment_rademacherChar (𝕜 := ℝ)]
      exact steinhausSecondMoment_comp_equiv (rademacherChar ℝ) eS (fun i : S' ↦ x i.val)
    rw [hrad_eq]
    exact hx_rad j hj_lt S' hS'_card
  choose y hy_norm hy_rad hy_spread using hy_ex
  let F' : ℕ → (ℕ →₀ 𝕜) → ℝ := fun m a ↦
    ‖∑ i : Fin (m + 1), a i.val • y m i‖
  have hF'_bound (m : ℕ) (a : ℕ →₀ 𝕜) :
      F' m a ∈ Set.Icc 0 (C₀ * ∑ i ∈ a.support, ‖a i‖) := by
    refine ⟨norm_nonneg _, ?_⟩
    calc ‖∑ i : Fin (m + 1), a i.val • y m i‖
        ≤ ∑ i : Fin (m + 1), ‖a i.val • y m i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (m + 1), C₀ * ‖a i.val‖ := sum_le_sum fun i _ ↦ by
            rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hy_norm m i).2 (norm_nonneg _)
      _ = C₀ * ∑ i : Fin (m + 1), ‖a i.val‖ := (mul_sum _ _ _).symm
      _ ≤ C₀ * ∑ i ∈ a.support, ‖a i‖ := by
            refine mul_le_mul_of_nonneg_left ?_ hC₀.le
            have hsum_eq : ∑ i : Fin (m + 1), ‖a i.val‖ = ∑ k ∈ range (m + 1), ‖a k‖ :=
              Fin.sum_univ_eq_sum_range (fun k ↦ ‖a k‖) (m + 1)
            rw [hsum_eq]
            have h1 : ∑ k ∈ range (m + 1), ‖a k‖ =
                ∑ k ∈ (range (m + 1)) ∩ a.support, ‖a k‖ := by
              symm
              refine Finset.sum_subset inter_subset_left fun k _ hk ↦ ?_
              have hnot : k ∉ a.support := fun hm ↦ hk (mem_inter.2 ⟨‹_›, hm⟩)
              simp [Finsupp.notMem_support_iff.1 hnot]
            rw [h1]
            exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ norm_nonneg _
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hlim (a : ℕ →₀ 𝕜) := exists_ultrafilter_limit_Icc (fun m ↦ F' m a) 𝒰 (fun m ↦ hF'_bound m a)
  let ν₀ : (ℕ →₀ 𝕜) → ℝ := fun a ↦ Classical.choose (hlim a)
  have hν_tendsto (a : ℕ →₀ 𝕜) : Tendsto (fun m ↦ F' m a) (𝒰 : Filter ℕ) (𝓝 (ν₀ a)) :=
    (Classical.choose_spec (hlim a)).2
  have hν_nonneg (a : ℕ →₀ 𝕜) : 0 ≤ ν₀ a := (Classical.choose_spec (hlim a)).1.1
  have hν_zero : ν₀ 0 = 0 := tendsto_nhds_unique (hν_tendsto 0) (by simp [F'])
  have hν_tri (a b : ℕ →₀ 𝕜) : ν₀ (a + b) ≤ ν₀ a + ν₀ b :=
    le_of_tendsto_of_tendsto' (hν_tendsto (a + b)) ((hν_tendsto a).add (hν_tendsto b)) fun m ↦ by
      dsimp [F']
      have hsum : ∑ i : Fin (m + 1), (a + b) i.val • y m i =
          (∑ i : Fin (m + 1), a i.val • y m i) + ∑ i : Fin (m + 1), b i.val • y m i := by
        rw [← Finset.sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by simp [add_smul]
      rw [hsum]; exact norm_add_le _ _
  have hν_smul (c : 𝕜) (a : ℕ →₀ 𝕜) : ν₀ (c • a) = ‖c‖ * ν₀ a :=
    tendsto_nhds_unique (hν_tendsto (c • a)) (by
      have hEq : (fun m ↦ F' m (c • a)) = (fun m ↦ ‖c‖ * F' m a) := by
        ext m; dsimp [F']
        have hsum : ∑ i : Fin (m + 1), (c • a) i.val • y m i =
            c • ∑ i : Fin (m + 1), a i.val • y m i := by
          rw [smul_sum]
          exact sum_congr rfl fun i _ ↦ by simp [smul_smul]
        rw [hsum, norm_smul]
      rw [hEq]
      exact (hν_tendsto a).const_mul ‖c‖)
  have hν_neg (a : ℕ →₀ 𝕜) : ν₀ (-a) = ν₀ a := by
    have : -a = (-1 : 𝕜) • a := by simp
    rw [this, hν_smul, norm_neg, norm_one, one_mul]
  have hν_single_lo (k : ℕ) : (1 / 2 : ℝ) ≤ ν₀ (Finsupp.single k (1 : 𝕜)) := by
    refine ge_of_tendsto (hν_tendsto (Finsupp.single k 1)) ?_
    refine h𝒰_le (eventually_atTop.2 ⟨k, fun m hm ↦ ?_⟩)
    dsimp [F']
    have hsum : ∑ i : Fin (m + 1), (Finsupp.single k (1 : 𝕜)) i.val • y m i =
        y m ⟨k, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨k, by omega⟩]
      · simp
      · intro i _ hi
        have hne : k ≠ i.val := fun h ↦ hi (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (mem_univ _) h
    rw [hsum]
    exact (hy_norm m _).1
  have hν_spread : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ a : ℕ →₀ 𝕜, ν₀ (a.mapDomain φ) = ν₀ a := by
    intro φ hφ a
    set M := ∑ i ∈ a.support, ‖a i‖ + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
    let n := suppWidth a
    have ha_supp : a.support ⊆ range n := support_subset_range_suppWidth a
    let N₀ := max n (φ n + 1)
    have hdiff_tendsto : Tendsto (fun m ↦ |F' m (a.mapDomain φ) - F' m a|)
        (𝒰 : Filter ℕ) (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ M / ((m + 1 : ℕ) : ℝ)) (𝒰 : Filter ℕ) (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ M * (((m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 (M * 0)) :=
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
            (tendsto_add_atTop_nat 1))).const_mul M
        simpa [div_eq_mul_inv] using h1.mono_left h𝒰_le
      refine squeeze_zero_norm' ?_ h0
      refine h𝒰_le (eventually_atTop.2 ⟨N₀, fun m hm ↦ ?_⟩)
      rw [Real.norm_eq_abs, abs_abs]
      have hn_le : n ≤ m + 1 := by have : n ≤ N₀ := le_max_left _ _; omega
      have hφn_le : φ n < m + 1 := by have : φ n + 1 ≤ N₀ := le_max_right _ _; omega
      let c : Fin n → 𝕜 := fun r ↦ ((M⁻¹ : ℝ) : 𝕜) * a r.val
      have hc_le : ∀ r : Fin n, ‖c r‖ ≤ 1 := fun r ↦ by
        dsimp [c]
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hM_pos),
          inv_mul_le_iff₀ hM_pos, mul_one]
        by_cases hr : r.val ∈ a.support
        · have hle : ‖a r.val‖ ≤ ∑ i ∈ a.support, ‖a i‖ :=
            single_le_sum (fun _ _ ↦ norm_nonneg _) hr
          linarith
        · rw [Finsupp.notMem_support_iff.1 hr, norm_zero]; linarith
      let θ₁ : Fin n ↪o Fin (m + 1) :=
        OrderEmbedding.ofStrictMono (fun r ↦ ⟨r.val, by omega⟩) (fun _ _ h ↦ h)
      let θ₂ : Fin n ↪o Fin (m + 1) :=
        OrderEmbedding.ofStrictMono (fun r ↦ ⟨φ r.val, (hφ r.isLt).trans hφn_le⟩)
          (fun _ _ h ↦ hφ h)
      have hsp := hy_spread m n hn_le c hc_le θ₂ θ₁
      have hsum1 : ∑ r : Fin n, c r • y m (θ₁ r) =
          ((M⁻¹ : ℝ) : 𝕜) • ∑ i : Fin (m + 1), a i.val • y m i := by
        rw [smul_sum]
        have hfilt : ∑ i : Fin (m + 1), ((M⁻¹ : ℝ) : 𝕜) • (a i.val • y m i) =
            ∑ i ∈ univ.filter (fun i : Fin (m + 1) ↦ i.val < n),
              ((M⁻¹ : ℝ) : 𝕜) • (a i.val • y m i) := by
          symm
          refine Finset.sum_subset (filter_subset _ _) fun i _ hi ↦ ?_
          have hnot : ¬i.val < n := fun hlt ↦ hi (mem_filter.2 ⟨mem_univ _, hlt⟩)
          have ha0 : a i.val = 0 :=
            Finsupp.notMem_support_iff.1 fun hm' ↦ hnot (mem_range.1 (ha_supp hm'))
          simp [ha0]
        rw [hfilt]
        refine Finset.sum_bij (fun r _ ↦ θ₁ r) ?_ ?_ ?_ ?_
        · intro r _; exact mem_filter.2 ⟨mem_univ _, r.isLt⟩
        · intro r₁ _ r₂ _ h; exact θ₁.injective h
        · intro i hi
          exact ⟨⟨i.val, (mem_filter.1 hi).2⟩, mem_univ _, Fin.ext rfl⟩
        · intro r _
          have hval : (θ₁ r).val = r.val := rfl
          rw [hval, smul_smul]
      have hsum2 : ∑ r : Fin n, c r • y m (θ₂ r) =
          ((M⁻¹ : ℝ) : 𝕜) • ∑ i : Fin (m + 1), (a.mapDomain φ) i.val • y m i := by
        rw [smul_sum]
        have hfilt : ∑ i : Fin (m + 1), ((M⁻¹ : ℝ) : 𝕜) • ((a.mapDomain φ) i.val • y m i) =
            ∑ i ∈ (univ : Finset (Fin n)).image θ₂,
              ((M⁻¹ : ℝ) : 𝕜) • ((a.mapDomain φ) i.val • y m i) := by
          symm
          refine Finset.sum_subset (subset_univ _) fun i _ hi ↦ ?_
          have h0 : (a.mapDomain φ) i.val = 0 := by
            by_cases hrg : i.val ∈ Set.range φ
            · obtain ⟨j, hj⟩ := hrg
              rw [← hj, Finsupp.mapDomain_apply_of_injective hφ.injective]
              by_cases hjlt : j < n
              · exfalso
                exact hi (mem_image.2 ⟨⟨j, hjlt⟩, mem_univ _, Fin.ext hj⟩)
              · exact Finsupp.notMem_support_iff.1 fun hmem ↦ hjlt (mem_range.1 (ha_supp hmem))
            · exact Finsupp.mapDomain_of_notMem_range _ _ hrg
          simp [h0]
        rw [hfilt, Finset.sum_image (fun r₁ _ r₂ _ h ↦ θ₂.injective h)]
        refine sum_congr rfl fun r _ ↦ ?_
        have hval : (θ₂ r).val = φ r.val := rfl
        rw [hval, Finsupp.mapDomain_apply_of_injective hφ.injective, smul_smul]
      rw [hsum1, hsum2, norm_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hM_pos),
        ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hM_pos)] at hsp
      have hmul := mul_le_mul_of_nonneg_left hsp hM_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul, mul_one_div] at hmul
      exact hmul
    have hlim_abs : Tendsto (fun m ↦ |F' m (a.mapDomain φ) - F' m a|)
        (𝒰 : Filter ℕ) (𝓝 |ν₀ (a.mapDomain φ) - ν₀ a|) :=
      ((hν_tendsto (a.mapDomain φ)).sub (hν_tendsto a)).abs
    have hzero_abs : |ν₀ (a.mapDomain φ) - ν₀ a| = 0 := tendsto_nhds_unique hlim_abs hdiff_tendsto
    exact sub_eq_zero.1 (abs_eq_zero.1 hzero_abs)
  have hν_rad (j : ℕ) :
      Real.sqrt (𝔼 δ : Fin (2 ^ j) → ZMod 2,
        ν₀ (∑ i : Fin (2 ^ j), rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) ^ 2) ≤
      C₁ * ((2 ^ j : ℕ) : ℝ) ^ (1 / q₀ + 2 * ε) := by
    have hsum_tendsto : ∀ (s : Finset (Fin (2 ^ j) → ZMod 2)),
        Tendsto (fun m ↦ ∑ δ ∈ s,
          F' m (∑ i : Fin (2 ^ j), rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) ^ 2)
        (𝒰 : Filter ℕ)
        (𝓝 (∑ δ ∈ s,
          ν₀ (∑ i : Fin (2 ^ j),
            rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) ^ 2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert δ s hδ ih =>
        simp_rw [sum_insert hδ]
        exact ((hν_tendsto _).pow 2).add ih
    have hsq_tendsto : Tendsto (fun m ↦
        𝔼 δ : Fin (2 ^ j) → ZMod 2,
          F' m (∑ i : Fin (2 ^ j), rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) ^ 2)
        (𝒰 : Filter ℕ)
        (𝓝 (𝔼 δ : Fin (2 ^ j) → ZMod 2,
          ν₀ (∑ i : Fin (2 ^ j),
            rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) ^ 2)) := by
      simp only [Finset.expect_eq_sum_div_card]
      exact (hsum_tendsto univ).div_const _
    have hsq_le : 𝔼 δ : Fin (2 ^ j) → ZMod 2,
        ν₀ (∑ i : Fin (2 ^ j), rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) ^ 2 ≤
        (C₁ * ((2 ^ j : ℕ) : ℝ) ^ (1 / q₀ + 2 * ε)) ^ 2 := by
      refine le_of_tendsto hsq_tendsto ?_
      refine h𝒰_le (eventually_atTop.2 ⟨2 ^ j, fun m hm ↦ ?_⟩)
      have h2j_le : 2 ^ j ≤ m + 1 := by omega
      let S : Finset (Fin (m + 1)) :=
        (univ : Finset (Fin (2 ^ j))).map (Fin.castLEEmb h2j_le)
      have hScard : S.card = 2 ^ j := by simp [S]
      have hrad_m := hy_rad m j h2j_le S hScard
      let eS : Fin (2 ^ j) ≃ S :=
        { toFun := fun i ↦ ⟨Fin.castLE h2j_le i, Finset.mem_map.2 ⟨i, mem_univ i, rfl⟩⟩
          invFun := fun i ↦ ⟨i.val.val, by
            obtain ⟨r, _, hr⟩ := Finset.mem_map.1 i.property
            have : i.val.val = r.val := congrArg Fin.val hr.symm
            omega⟩
          left_inv := fun i ↦ Fin.ext rfl
          right_inv := fun i ↦ Subtype.ext (Fin.ext rfl) }
      have hrad_eq : rademacherSecondMoment (fun i : Fin (2 ^ j) ↦ y m (Fin.castLE h2j_le i)) =
          rademacherSecondMoment (fun i : S ↦ y m i.val) := by
        rw [← steinhausSecondMoment_rademacherChar (𝕜 := ℝ),
          ← steinhausSecondMoment_rademacherChar (𝕜 := ℝ)]
        exact steinhausSecondMoment_comp_equiv (rademacherChar ℝ) eS (fun i : S ↦ y m i.val)
      have hF'_eq (δ : Fin (2 ^ j) → ZMod 2) :
          F' m (∑ i : Fin (2 ^ j), rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) =
            ‖∑ i : Fin (2 ^ j), rademacherChar ℝ (δ i) • y m (Fin.castLE h2j_le i)‖ := by
        dsimp [F']
        congr 1
        have hfilt : ∑ k : Fin (m + 1),
            (∑ i : Fin (2 ^ j), rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) k.val •
              y m k =
            ∑ k ∈ univ.filter (fun k : Fin (m + 1) ↦ k.val < 2 ^ j),
              (∑ i : Fin (2 ^ j), rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) k.val •
                y m k := by
          symm
          refine Finset.sum_subset (filter_subset _ _) fun k _ hk ↦ ?_
          have hnot : ¬k.val < 2 ^ j := fun hlt ↦ hk (mem_filter.2 ⟨mem_univ _, hlt⟩)
          have h0 : (∑ i : Fin (2 ^ j),
              rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) k.val = 0 := by
            rw [sum_apply]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hne : (i : ℕ) ≠ k.val := by omega
            simp [hne]
          rw [h0, zero_smul]
        rw [hfilt]
        symm
        refine Finset.sum_bij (fun i _ ↦ Fin.castLE h2j_le i) ?_ ?_ ?_ ?_
        · intro i _; exact mem_filter.2 ⟨mem_univ _, i.isLt⟩
        · intro i₁ _ i₂ _ h; exact Fin.castLE_injective h2j_le h
        · intro k hk; exact ⟨⟨k.val, (mem_filter.1 hk).2⟩, mem_univ _, Fin.ext rfl⟩
        · intro i _
          have hcoeff : (∑ r : Fin (2 ^ j),
              rademacherChar 𝕜 (δ r) • Finsupp.single (r : ℕ) (1 : 𝕜)) i.val =
              rademacherChar 𝕜 (δ i) := by
            rw [sum_apply]
            rw [Finset.sum_eq_single i]
            · simp
            · intro r _ hne
              simp [Fin.ext_iff.not.1 hne]
            · intro h; exact absurd (mem_univ _) h
          change rademacherChar ℝ (δ i) • y m (Fin.castLE h2j_le i) =
            (∑ r : Fin (2 ^ j),
              rademacherChar 𝕜 (δ r) • Finsupp.single (r : ℕ) (1 : 𝕜)) i.val •
              y m (Fin.castLE h2j_le i)
          rw [hcoeff, rademacherChar_apply, rademacherChar_apply]
          split_ifs <;> simp
      simp_rw [hF'_eq]
      have hsq' : 𝔼 δ : Fin (2 ^ j) → ZMod 2,
          ‖∑ i : Fin (2 ^ j), rademacherChar ℝ (δ i) • y m (Fin.castLE h2j_le i)‖ ^ 2 =
          rademacherSecondMoment (fun i : Fin (2 ^ j) ↦ y m (Fin.castLE h2j_le i)) ^ 2 := by
        rw [← steinhausSecondMoment_rademacherChar (𝕜 := ℝ), steinhausSecondMoment_sq]
      rw [hsq', hrad_eq]
      exact pow_le_pow_left₀ (rademacherSecondMoment_nonneg _) hrad_m 2
    exact Real.sqrt_le_iff.2 ⟨by positivity, hsq_le⟩
  set c₀ : ℝ := ν₀ (Finsupp.single 0 (1 : 𝕜) - Finsupp.single 1 (1 : 𝕜))
  have hν_rad_sub : Tendsto (fun j : ℕ ↦
      Real.sqrt (𝔼 δ : Fin (2 ^ j) → ZMod 2,
        ν₀ (∑ i : Fin (2 ^ j), rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) ^ 2) /
      Real.sqrt ((2 ^ j : ℕ) : ℝ)) atTop (𝓝 0) := by
    set γ : ℝ := 1 / 2 - (1 / q₀ + 2 * ε)
    have hγ : 0 < γ := by dsimp [γ]; linarith
    have hr_lt : (2 : ℝ) ^ (-γ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hγ)
    have hr_nn : 0 ≤ (2 : ℝ) ^ (-γ) := by positivity
    have h0 : Tendsto (fun j : ℕ ↦ C₁ * ((2 : ℝ) ^ (-γ)) ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul C₁
    refine squeeze_zero (fun j ↦ div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (fun j ↦ ?_) h0
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    rw [Real.sqrt_eq_rpow ((2 ^ j : ℕ) : ℝ)]
    calc Real.sqrt (𝔼 δ : Fin (2 ^ j) → ZMod 2,
            ν₀ (∑ i : Fin (2 ^ j), rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) ^ 2) /
            ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ)
        ≤ (C₁ * ((2 ^ j : ℕ) : ℝ) ^ (1 / q₀ + 2 * ε)) / ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_right (hν_rad j) (by positivity)
      _ = C₁ * ((2 : ℝ) ^ (-γ)) ^ j := by
            rw [mul_div_assoc, ← Real.rpow_sub h2j_pos,
              show (1 / q₀ + 2 * ε) - (1 / 2 : ℝ) = -γ by dsimp [γ]; ring]
            congr 1
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
              mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have hc₀_pos : 0 < c₀ :=
    diff_seminorm_pos hν_tri hν_smul hν_spread (by linarith [hν_single_lo 0])
      (fun j ↦ by positivity) hν_rad_sub
  let μ₀ : SpreadingNorm 𝕜 :=
    { toFun := fun a ↦ c₀⁻¹ * ν₀ (diffEmbed a)
      nonneg' := fun a ↦ mul_nonneg (inv_nonneg.2 hc₀_pos.le) (hν_nonneg _)
      zero' := by rw [diffEmbed_zero, hν_zero, mul_zero]
      triangle' := fun a b ↦ by
        rw [diffEmbed_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left (hν_tri _ _) (inv_nonneg.2 hc₀_pos.le)
      smul' := fun c a ↦ by
        rw [diffEmbed_smul, hν_smul]; ring
      single_one' := by
        rw [diffEmbed_single]
        simp only [mul_zero, zero_add]
        exact inv_mul_cancel₀ hc₀_pos.ne'
      spreading' := fun φ hφ a ↦ by rw [diff_spread_eq hν_spread hφ]
      suppression' := fun S a ↦
        mul_le_mul_of_nonneg_left
          (diff_suppression_uncond hν_tri hν_smul hν_spread S a)
          (inv_nonneg.2 hc₀_pos.le) }
  -- Prove `μ₀.FinRepIn X`.
  have hμ₀_FR : μ₀.FinRepIn X := by
    intro n δ hδ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨Fin.elim0, fun a ↦ by
        have ha : finToFinsupp a = 0 := by ext k; simp [finToFinsupp_apply]
        simp [ha, SpreadingNorm.map_zero]⟩
    set η : ℝ := δ / (4 * (n : ℝ) * (2 * c₀⁻¹ * C₀ + 1))
    have hη : 0 < η := by positivity
    have hS_comp : IsCompact (Metric.sphere (0 : Fin n → 𝕜) 1) :=
      @isCompact_sphere _ _ (FiniteDimensional.proper_rclike 𝕜 (Fin n → 𝕜)) 0 1
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1 hS_comp.totallyBounded η hη
    let Net : Finset (Fin n → 𝕜) := ht_fin.toFinset
    have hmem_m : {m : ℕ | 2 * n ≤ m + 1} ∈ (𝒰 : Filter ℕ) :=
      h𝒰_le (eventually_atTop.2 ⟨2 * n, fun m hm ↦ by omega⟩)
    have hmem_b (b : Fin n → 𝕜) :
        {m : ℕ | |c₀⁻¹ * F' m (diffEmbed (finToFinsupp b)) - μ₀ (finToFinsupp b)| < δ / 2} ∈
          (𝒰 : Filter ℕ) := by
      have htend : Tendsto (fun m ↦ c₀⁻¹ * F' m (diffEmbed (finToFinsupp b)))
          (𝒰 : Filter ℕ) (𝓝 (μ₀ (finToFinsupp b))) :=
        (hν_tendsto (diffEmbed (finToFinsupp b))).const_mul c₀⁻¹
      exact Metric.tendsto_nhds.1 htend (δ / 2) (by positivity)
    have hall : {m : ℕ | 2 * n ≤ m + 1 ∧ ∀ b ∈ Net,
        |c₀⁻¹ * F' m (diffEmbed (finToFinsupp b)) - μ₀ (finToFinsupp b)| < δ / 2} ∈
        (𝒰 : Filter ℕ) := by
      have h1 : {m : ℕ | ∀ b ∈ Net,
          |c₀⁻¹ * F' m (diffEmbed (finToFinsupp b)) - μ₀ (finToFinsupp b)| < δ / 2} ∈
          (𝒰 : Filter ℕ) := by
        have hEq : {m : ℕ | ∀ b ∈ Net,
            |c₀⁻¹ * F' m (diffEmbed (finToFinsupp b)) - μ₀ (finToFinsupp b)| < δ / 2} =
            ⋂ b ∈ Net, {m : ℕ |
              |c₀⁻¹ * F' m (diffEmbed (finToFinsupp b)) - μ₀ (finToFinsupp b)| < δ / 2} := by
          ext m; simp
        rw [hEq]
        exact (Filter.biInter_finset_mem Net).2 fun b _ ↦ hmem_b b
      exact Filter.inter_mem hmem_m h1
    obtain ⟨m, hm_ge, hm_net⟩ := Filter.nonempty_of_mem hall
    let z : Fin n → X := fun i ↦
      ((c₀⁻¹ : ℝ) : 𝕜) • (y m ⟨2 * i.val, by omega⟩ - y m ⟨2 * i.val + 1, by omega⟩)
    have hz_norm (i : Fin n) : ‖z i‖ ≤ 2 * c₀⁻¹ * C₀ := by
      dsimp [z]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hc₀_pos)]
      have h1 := norm_sub_le (y m ⟨2 * i.val, by omega⟩) (y m ⟨2 * i.val + 1, by omega⟩)
      have h2 := (hy_norm m ⟨2 * i.val, by omega⟩).2
      have h3 := (hy_norm m ⟨2 * i.val + 1, by omega⟩).2
      nlinarith [inv_pos.2 hc₀_pos]
    have hsum_z (b : Fin n → 𝕜) :
        ‖∑ i : Fin n, b i • z i‖ = c₀⁻¹ * F' m (diffEmbed (finToFinsupp b)) := by
      dsimp [z, F']
      have hrew : ∑ i : Fin n, b i • (((c₀⁻¹ : ℝ) : 𝕜) •
          (y m ⟨2 * i.val, by omega⟩ - y m ⟨2 * i.val + 1, by omega⟩)) =
          ((c₀⁻¹ : ℝ) : 𝕜) • ∑ k : Fin (m + 1), (diffEmbed (finToFinsupp b)) k.val • y m k := by
        rw [smul_sum]
        have hfilt : ∑ k : Fin (m + 1),
            ((c₀⁻¹ : ℝ) : 𝕜) • ((diffEmbed (finToFinsupp b)) k.val • y m k) =
            ∑ k ∈ univ.filter (fun k : Fin (m + 1) ↦ k.val < 2 * n),
              ((c₀⁻¹ : ℝ) : 𝕜) • ((diffEmbed (finToFinsupp b)) k.val • y m k) := by
          symm
          refine Finset.sum_subset (filter_subset _ _) fun k _ hk ↦ ?_
          have hnot : ¬k.val < 2 * n := fun hlt ↦ hk (mem_filter.2 ⟨mem_univ _, hlt⟩)
          have h0 : (diffEmbed (finToFinsupp b)) k.val = 0 :=
            Finsupp.notMem_support_iff.1 fun hmem' ↦
              hnot (mem_range.1 (diffEmbed_support_subset (finToFinsupp_support_subset b) hmem'))
          simp [h0]
        rw [hfilt]
        let f_pair : Fin n × Fin 2 → Fin (m + 1) :=
          fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
        have hbij : ∑ k ∈ univ.filter (fun k : Fin (m + 1) ↦ k.val < 2 * n),
            ((c₀⁻¹ : ℝ) : 𝕜) • ((diffEmbed (finToFinsupp b)) k.val • y m k) =
            ∑ p : Fin n × Fin 2,
              ((c₀⁻¹ : ℝ) : 𝕜) • ((diffEmbed (finToFinsupp b)) (f_pair p).val • y m
                  (f_pair p)) := by
          symm
          refine Finset.sum_bij (fun p _ ↦ f_pair p) ?_ ?_ ?_ ?_
          · intro p _; exact mem_filter.2 ⟨mem_univ _, by dsimp [f_pair]; omega⟩
          · intro p₁ _ p₂ _ h
            have hv := congrArg Fin.val h
            dsimp [f_pair] at hv
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          · intro k hk
            have hklt : k.val < 2 * n := (mem_filter.1 hk).2
            exact ⟨(⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ two_pos⟩), mem_univ _,
              Fin.ext (by dsimp [f_pair]; omega)⟩
          · intro _ _; rfl
        rw [hbij, Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_two]
        dsimp [f_pair]
        simp only [diffEmbed_apply, finToFinsupp_apply]
        have hev1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
        have hdiv1 : (2 * i.val + 1) / 2 = i.val := by omega
        simp only [hev1, hdiv1, i.isLt, ↓reduceIte, ↓reduceDIte]
        have hev0 : (2 * i.val) % 2 = 0 := by omega
        have hdiv0 : (2 * i.val) / 2 = i.val := by omega
        simp only [hev0, hdiv0, i.isLt, ↓reduceIte, ↓reduceDIte]
        rw [smul_sub, smul_sub, smul_comm (b i) ((c₀⁻¹ : ℝ) : 𝕜), smul_comm (b i) ((c₀⁻¹ : ℝ) : 𝕜),
          neg_smul, smul_neg, sub_eq_add_neg]
      rw [hrew, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hc₀_pos)]
    refine ⟨z, fun a ↦ ?_⟩
    by_cases ha0 : a = 0
    · subst ha0; simp [finToFinsupp_zero, SpreadingNorm.map_zero]
    have hna_pos : 0 < ‖a‖ := norm_pos_iff.2 ha0
    let u : Fin n → 𝕜 := ((‖a‖⁻¹ : ℝ) : 𝕜) • a
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hna_pos.ne']
    have hu_sphere : u ∈ Metric.sphere (0 : Fin n → 𝕜) 1 := by
      simp [hu_norm]
    have hμu_ge1 : 1 ≤ μ₀ (finToFinsupp u) := by
      have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup univ hne (fun i : Fin n ↦ ‖u i‖₊)
      have hnorm_eq : ‖u‖ = ‖u i₀‖ := by
        rw [Pi.norm_def, hi₀]; rfl
      have hle := μ₀.norm_apply_le (finToFinsupp u) i₀.val
      rw [finToFinsupp_apply] at hle
      simp only [i₀.isLt, ↓reduceDIte] at hle
      linarith [hnorm_eq, hu_norm]
    have hcov := ht_cov hu_sphere
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at hcov
    obtain ⟨b, hbt, hbu⟩ := hcov
    have hbNet : b ∈ Net := ht_fin.mem_toFinset.2 hbt
    have hdiff_z : |‖∑ i : Fin n, u i • z i‖ - ‖∑ i : Fin n, b i • z i‖| ≤ δ / 4 := by
      calc |‖∑ i : Fin n, u i • z i‖ - ‖∑ i : Fin n, b i • z i‖|
          ≤ ‖∑ i : Fin n, (u i - b i) • z i‖ := by
              have := abs_norm_sub_norm_le (∑ i : Fin n, u i • z i) (∑ i : Fin n, b i • z i)
              rw [← Finset.sum_sub_distrib] at this
              simpa [sub_smul] using this
        _ ≤ ∑ i : Fin n, ‖(u i - b i) • z i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, η * (2 * c₀⁻¹ * C₀) := sum_le_sum fun i _ ↦ by
              rw [norm_smul]
              exact mul_le_mul ((norm_le_pi_norm (u - b) i).trans hbu.le) (hz_norm i)
                (norm_nonneg _) hη.le
        _ = (n : ℝ) * η * (2 * c₀⁻¹ * C₀) := by simp [mul_assoc]
        _ ≤ δ / 4 := by
              dsimp [η]
              have hpos_d : (0 : ℝ) < 4 * (n : ℝ) * (2 * c₀⁻¹ * C₀ + 1) := by positivity
              rw [show (n : ℝ) * (δ / (4 * (n : ℝ) * (2 * c₀⁻¹ * C₀ + 1))) * (2 * c₀⁻¹ * C₀) =
                  δ * ((n : ℝ) * (2 * c₀⁻¹ * C₀)) / (4 * (n : ℝ) * (2 * c₀⁻¹ * C₀ + 1)) by ring,
                div_le_iff₀ hpos_d]
              nlinarith
    have hdiff_μ : |μ₀ (finToFinsupp u) - μ₀ (finToFinsupp b)| ≤ δ / 4 := by
      calc |μ₀ (finToFinsupp u) - μ₀ (finToFinsupp b)|
          ≤ μ₀ (finToFinsupp (u - b)) := by
              rw [finToFinsupp_sub]; exact μ₀.abs_sub_le _ _
        _ ≤ ∑ k ∈ (finToFinsupp (u - b)).support, ‖finToFinsupp (u - b) k‖ := μ₀.le_sum_norm _
        _ ≤ ∑ k ∈ range n, ‖finToFinsupp (u - b) k‖ :=
              sum_le_sum_of_subset_of_nonneg (finToFinsupp_support_subset _) fun _ _ _ ↦
                norm_nonneg _
        _ ≤ ∑ _k ∈ range n, η := sum_le_sum fun k hk ↦ by
              rw [finToFinsupp_apply]
              have hkn : k < n := mem_range.1 hk
              simp only [hkn, ↓reduceDIte, Pi.sub_apply]
              exact (norm_le_pi_norm (u - b) ⟨k, hkn⟩).trans hbu.le
        _ = (n : ℝ) * η := by simp
        _ ≤ δ / 4 := by
              dsimp [η]
              have hpos_d : (0 : ℝ) < 4 * (n : ℝ) * (2 * c₀⁻¹ * C₀ + 1) := by positivity
              rw [show (n : ℝ) * (δ / (4 * (n : ℝ) * (2 * c₀⁻¹ * C₀ + 1))) =
                  (δ * (n : ℝ)) / (4 * (n : ℝ) * (2 * c₀⁻¹ * C₀ + 1)) by ring,
                div_le_iff₀ hpos_d]
              have hnn : 0 ≤ δ * (n : ℝ) * (2 * c₀⁻¹ * C₀) := by positivity
              linarith
    have hnet_b := hm_net b hbNet
    rw [← hsum_z b] at hnet_b
    have hclose_u : |‖∑ i : Fin n, u i • z i‖ - μ₀ (finToFinsupp u)| ≤ δ := by
      have h1 := abs_sub_le ‖∑ i : Fin n, u i • z i‖ ‖∑ i : Fin n, b i • z i‖ (μ₀ (finToFinsupp u))
      have h2 := abs_sub_le ‖∑ i : Fin n, b i • z i‖ (μ₀ (finToFinsupp b)) (μ₀ (finToFinsupp u))
      rw [abs_sub_comm (μ₀ (finToFinsupp b))] at h2
      linarith
    have ha_eq : a = ((‖a‖ : ℝ) : 𝕜) • u := by
      ext i
      simp only [u, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hna_pos.ne', map_one, one_mul]
    have hsum_scale : ‖∑ i : Fin n, a i • z i‖ = ‖a‖ * ‖∑ i : Fin n, u i • z i‖ := by
      conv_lhs => rw [ha_eq]
      have hrew : ∑ i : Fin n, (((‖a‖ : ℝ) : 𝕜) • u) i • z i =
          ((‖a‖ : ℝ) : 𝕜) • ∑ i : Fin n, u i • z i := by
        rw [smul_sum]
        exact sum_congr rfl fun i _ ↦ by simp [smul_smul]
      rw [hrew, norm_smul, RCLike.norm_ofReal, abs_of_pos hna_pos]
    have hμ_scale : μ₀ (finToFinsupp a) = ‖a‖ * μ₀ (finToFinsupp u) := by
      conv_lhs => rw [ha_eq, finToFinsupp_smul, μ₀.smul, RCLike.norm_ofReal, abs_of_pos hna_pos]
    rw [hsum_scale, hμ_scale]
    have hlo_u : (1 - δ) * μ₀ (finToFinsupp u) ≤ ‖∑ i : Fin n, u i • z i‖ := by
      have := (abs_le.1 hclose_u).1; nlinarith
    have hhi_u : ‖∑ i : Fin n, u i • z i‖ ≤ (1 + δ) * μ₀ (finToFinsupp u) := by
      have := (abs_le.1 hclose_u).2; nlinarith
    constructor
    · calc (1 - δ) * (‖a‖ * μ₀ (finToFinsupp u))
          = ‖a‖ * ((1 - δ) * μ₀ (finToFinsupp u)) := by ring
        _ ≤ ‖a‖ * ‖∑ i : Fin n, u i • z i‖ := mul_le_mul_of_nonneg_left hlo_u hna_pos.le
    · calc ‖a‖ * ‖∑ i : Fin n, u i • z i‖
          ≤ ‖a‖ * ((1 + δ) * μ₀ (finToFinsupp u)) := mul_le_mul_of_nonneg_left hhi_u hna_pos.le
        _ = (1 + δ) * (‖a‖ * μ₀ (finToFinsupp u)) := by ring
  -- Prove upper constant-block bound `μ₀ (constBlock 𝕜 m) ≤ C * m ^ (1/q₀ + 2*ε)`.
  set C_blk : ℝ := 4 * c₀⁻¹ * C₁ * (4 : ℝ) ^ (1 / q₀ + 2 * ε)
  refine ⟨μ₀, C_blk, by positivity, hμ₀_FR, fun m hm ↦ ?_⟩
  have hpow2 (j : ℕ) :
      μ₀ (constBlock 𝕜 (2 ^ j)) ≤
        2 * c₀⁻¹ * C₁ * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 / q₀ + 2 * ε) := by
    have hpt (δ : Fin (2 ^ (j + 1)) → ZMod 2) :
        μ₀ (constBlock 𝕜 (2 ^ j)) ≤
          μ₀ (∑ i : Fin (2 ^ (j + 1)),
            rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) := by
      let S₀ := (univ : Finset (Fin (2 ^ (j + 1)))).filter (fun i ↦ δ i = 0)
      let S₁ := (univ : Finset (Fin (2 ^ (j + 1)))).filter (fun i ↦ δ i ≠ 0)
      have hcard_sum : S₀.card + S₁.card = 2 ^ (j + 1) := by
        have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.2 fun i h0 h1 ↦ by
          dsimp only [S₀, S₁] at h0 h1
          exact (mem_filter.1 h1).2 (mem_filter.1 h0).2
        rw [← card_union_of_disjoint hdisj]
        have hunion : S₀ ∪ S₁ = univ := by
          ext i; simp only [S₀, S₁, mem_union, mem_filter, mem_univ, true_and, iff_true]
          exact em _
        rw [hunion, card_univ, Fintype.card_fin]
      have h2j : 2 ^ j ≤ S₀.card ∨ 2 ^ j ≤ S₁.card := by
        have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
        omega
      let v := ∑ i : Fin (2 ^ (j + 1)), rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)
      have hv_apply (k : ℕ) :
          v k = if hk : k < 2 ^ (j + 1) then rademacherChar 𝕜 (δ ⟨k, hk⟩) else 0 := by
        simp only [v, sum_apply, smul_apply, Finsupp.single_apply, smul_eq_mul]
        split_ifs with hk
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro i _ hne; simp [Ne.symm (Fin.ext_iff.not.1 hne)]
          · intro h; exact absurd (mem_univ _) h
        · refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp [show k ≠ (i : ℕ) by omega]
      rcases h2j with h0 | h1
      · obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq h0
        let Tnat : Finset ℕ := T.image Fin.val
        have hTnat_card : Tnat.card = 2 ^ j := by
          rw [card_image_of_injective _ Fin.val_injective, hTcard]
        have hfilt : v.filter (· ∈ Tnat) = indicatorVec 𝕜 Tnat := by
          ext k
          rw [Finsupp.filter_apply, hv_apply, indicatorVec_apply]
          by_cases hk : k ∈ Tnat
          · obtain ⟨i, hiT, rfl⟩ := mem_image.1 hk
            have hδi : δ i = 0 := (mem_filter.1 (hTS hiT)).2
            simp [hk, i.isLt, hδi, rademacherChar_apply]
          · simp [hk]
        rw [← hTnat_card, ← μ₀.indicatorVec_eq_constBlock Tnat, ← hfilt]
        exact μ₀.suppression Tnat v
      · obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq h1
        let Tnat : Finset ℕ := T.image Fin.val
        have hTnat_card : Tnat.card = 2 ^ j := by
          rw [card_image_of_injective _ Fin.val_injective, hTcard]
        have hfilt : v.filter (· ∈ Tnat) = -(indicatorVec 𝕜 Tnat) := by
          ext k
          rw [Finsupp.filter_apply, hv_apply, neg_apply, indicatorVec_apply]
          by_cases hk : k ∈ Tnat
          · obtain ⟨i, hiT, rfl⟩ := mem_image.1 hk
            have hδi : δ i ≠ 0 := (mem_filter.1 (hTS hiT)).2
            simp [hk, i.isLt, hδi, rademacherChar_apply]
          · simp [hk]
        rw [← hTnat_card, ← μ₀.indicatorVec_eq_constBlock Tnat, ← μ₀.neg, ← hfilt]
        exact μ₀.suppression Tnat v
    have hpt_le (δ : Fin (2 ^ (j + 1)) → ZMod 2) :
        μ₀ (∑ i : Fin (2 ^ (j + 1)),
            rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) ≤
          2 * c₀⁻¹ * ν₀ (∑ i : Fin (2 ^ (j + 1)),
            rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) := by
      set u := ∑ i : Fin (2 ^ (j + 1)), rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)
      have hdecomp : diffEmbed u =
          u.mapDomain (fun n : ℕ ↦ 2 * n) - u.mapDomain (fun n : ℕ ↦ 2 * n + 1) := by
        ext k
        rw [diffEmbed_apply, sub_apply]
        by_cases hev : k % 2 = 0
        · have hk0 : 2 * (k / 2) = k := by omega
          have hnot1 : k ∉ Set.range (fun n : ℕ ↦ 2 * n + 1) := by
            rintro ⟨n, hn⟩; dsimp only at hn; omega
          rw [Finsupp.mapDomain_of_notMem_range _ _ hnot1]
          have hev_map : (u.mapDomain (fun n : ℕ ↦ 2 * n)) k = u (k / 2) := by
            conv_lhs => rw [← hk0]
            exact Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ by omega) u (k / 2)
          rw [hev_map]
          simp [hev]
        · have hk1 : 2 * (k / 2) + 1 = k := by omega
          have hnot0 : k ∉ Set.range (fun n : ℕ ↦ 2 * n) := by
            rintro ⟨n, hn⟩; dsimp only at hn; omega
          rw [Finsupp.mapDomain_of_notMem_range _ _ hnot0]
          have hodd_map : (u.mapDomain (fun n : ℕ ↦ 2 * n + 1)) k = u (k / 2) := by
            conv_lhs => rw [← hk1]
            exact Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ by omega) u (k / 2)
          rw [hodd_map]
          simp [hev]
      change c₀⁻¹ * ν₀ (diffEmbed u) ≤ 2 * c₀⁻¹ * ν₀ u
      have htri : ν₀ (diffEmbed u) ≤ 2 * ν₀ u := by
        rw [hdecomp, sub_eq_add_neg]
        have h1 := hν_tri (u.mapDomain (fun n ↦ 2 * n)) (-(u.mapDomain (fun n ↦ 2 * n + 1)))
        rw [hν_neg, hν_spread (fun _ _ h ↦ by omega), hν_spread (fun _ _ h ↦ by omega)] at h1
        linarith
      nlinarith [inv_pos.2 hc₀_pos]
    have hsq : μ₀ (constBlock 𝕜 (2 ^ j)) ^ 2 ≤
        (2 * c₀⁻¹) ^ 2 * 𝔼 δ : Fin (2 ^ (j + 1)) → ZMod 2,
          ν₀ (∑ i : Fin (2 ^ (j + 1)),
            rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) ^ 2 := by
      calc μ₀ (constBlock 𝕜 (2 ^ j)) ^ 2
          = 𝔼 _δ : Fin (2 ^ (j + 1)) → ZMod 2, μ₀ (constBlock 𝕜 (2 ^ j)) ^ 2 := by
              rw [expect_const]; simp
        _ ≤ 𝔼 δ : Fin (2 ^ (j + 1)) → ZMod 2,
              (2 * c₀⁻¹ * ν₀ (∑ i : Fin (2 ^ (j + 1)),
                rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜))) ^ 2 :=
              expect_le_expect fun δ _ ↦
                pow_le_pow_left₀ (μ₀.nonneg _) ((hpt δ).trans (hpt_le δ)) 2
        _ = (2 * c₀⁻¹) ^ 2 * 𝔼 δ : Fin (2 ^ (j + 1)) → ZMod 2,
              ν₀ (∑ i : Fin (2 ^ (j + 1)),
                rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) ^ 2 := by
              simp_rw [mul_pow]; rw [← mul_expect]
    have hsqrt : μ₀ (constBlock 𝕜 (2 ^ j)) ≤
        (2 * c₀⁻¹) * Real.sqrt (𝔼 δ : Fin (2 ^ (j + 1)) → ZMod 2,
          ν₀ (∑ i : Fin (2 ^ (j + 1)),
            rademacherChar 𝕜 (δ i) • Finsupp.single (i : ℕ) (1 : 𝕜)) ^ 2) := by
      rw [← Real.sqrt_sq (μ₀.nonneg _), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * c₀⁻¹),
        ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    have hrad := hν_rad (j + 1)
    have hmul := mul_le_mul_of_nonneg_left hrad (by positivity : (0 : ℝ) ≤ 2 * c₀⁻¹)
    linarith
  let j := Nat.clog 2 m
  have hm_le : m ≤ 2 ^ j := Nat.le_pow_clog one_lt_two m
  have h2j_le : 2 ^ j ≤ 2 * m := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp [j]
    · have hj1 : 1 ≤ j := by
        by_contra! h0
        have hj0 : j = 0 := by omega
        rw [hj0] at hm_le; omega
      have hlt : 2 ^ (j - 1) < m := Nat.pow_pred_clog_lt_self 2 hm2
      have : 2 ^ j = 2 * 2 ^ (j - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ, mul_comm]
      omega
  have h2j1_le : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
    have : 2 ^ (j + 1) ≤ 4 * m := by rw [pow_succ]; omega
    exact_mod_cast this
  calc μ₀ (constBlock 𝕜 m)
      ≤ μ₀ (constBlock 𝕜 (2 ^ j)) := μ₀.constBlock_mono hm_le
    _ ≤ 2 * c₀⁻¹ * C₁ * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 / q₀ + 2 * ε) := hpow2 j
    _ ≤ 2 * c₀⁻¹ * C₁ * (4 * (m : ℝ)) ^ (1 / q₀ + 2 * ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) h2j1_le (by positivity)) (by positivity)
    _ = 2 * c₀⁻¹ * C₁ * (4 : ℝ) ^ (1 / q₀ + 2 * ε) * (m : ℝ) ^ (1 / q₀ + 2 * ε) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    _ ≤ C_blk * (m : ℝ) ^ (1 / q₀ + 2 * ε) := by
          dsimp [C_blk]
          have hpos_r : 0 ≤ c₀⁻¹ * C₁ * ((4 : ℝ) ^ (1 / q₀ + 2 * ε) *
              (m : ℝ) ^ (1 / q₀ + 2 * ε)) := by positivity
          linarith

end BrunelSucheston

end PaperLib

end

