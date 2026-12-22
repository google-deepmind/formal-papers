module

public import PaperLib.Combinatorics.RandomBipartite.Basic
public import PaperLib.Combinatorics.RandomBipartite.Threshold
public import PaperLib.Combinatorics.RandomBipartite.TwoCoreRate
public import PaperLib.Combinatorics.RandomBipartite.TwoCoreStructure
public import PaperLib.Combinatorics.RandomBipartite.PeelingMartingale
public import PaperLib.Combinatorics.RandomBipartite.PeelingChebyshev

/-!
# Subcritical 2-Core Peeling Concentration for Random Bipartite Graphs

Establishes polynomial concentration (`O(1 / n)`) for the typical size and aspect ratio of the
2-core of a uniform `k`-left-regular bipartite graph (`k ≥ 3`) at a subcritical density
`α < α₁ < c*_k`, using purely finite Chebyshev bounds and standard Lean axioms.

## Main declarations

- `SimpleGraph.binsZero`, `SimpleGraph.binsZero_def`, `SimpleGraph.binsOne`,
  `SimpleGraph.binsOne_def`, `SimpleGraph.binsZero_var_le`, `SimpleGraph.binsOne_var_le`:
  exact first- and second-moment variance bounds for empty and singleton bins under uniform
  balls-in-bins allocations `Fin M → Fin n`.
- `SimpleGraph.abs_one_sub_inv_pow_sub_exp_le`: elementary finite-sample Poisson approximation
  `|(1 - 1 / n)^M - exp (-M / n)| ≤ k / n` for `M ≤ k * n`.
- `SimpleGraph.suffixHeavy_chebyshev_le`: uniform Chebyshev deviation bound for
  `suffixHeavyVerts` and `suffixHeavyHalfEdges` over `(Fin N → Fin n) × Equiv.Perm (Fin N)`.
- `SimpleGraph.KLeftRegularConfig.exists_subcritical_twoCore_typical_prob_le`: subcritical
  `O(1 / n)` probability bound for the non-typical 2-core event under `kLeftRegularMeasure`.

## References

* Megha Khosla, Avishek Anand, *Revisiting the Auction Algorithm for Weighted Bipartite Perfect
  Matchings*, arXiv:2101.07155 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Set
open scoped BigOperators Topology

namespace SimpleGraph

open PaperLib.Combinatorics.RandomBipartite

/-! ### 1. Balls-in-bins elementary moments, variance, and suffix concentration -/

section BallsInBins

/-- Number of empty bins in a balls-in-bins assignment `y : Fin M → Fin n`. -/
def binsZero {M n : ℕ} (y : Fin M → Fin n) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ (Finset.univ.filter fun i : Fin M ↦ y i = v).card = 0).card

/-- Definitional unfolding of `SimpleGraph.binsZero`. -/
theorem binsZero_def {M n : ℕ} (y : Fin M → Fin n) :
    binsZero y =
      (Finset.univ.filter fun v : Fin n ↦
        (Finset.univ.filter fun i : Fin M ↦ y i = v).card = 0).card := by
  rfl

/-- Number of singleton (load-1) bins in a balls-in-bins assignment `y : Fin M → Fin n`. -/
def binsOne {M n : ℕ} (y : Fin M → Fin n) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ (Finset.univ.filter fun i : Fin M ↦ y i = v).card = 1).card

/-- Definitional unfolding of `SimpleGraph.binsOne`. -/
theorem binsOne_def {M n : ℕ} (y : Fin M → Fin n) :
    binsOne y =
      (Finset.univ.filter fun v : Fin n ↦
        (Finset.univ.filter fun i : Fin M ↦ y i = v).card = 1).card := by
  rfl

private theorem card_sub_finset {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card {w : Fin n // w ∉ S} = n - S.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

private theorem card_fixed_avoid {M n : ℕ} (I : Finset (Fin M)) (V : Finset (Fin n))
    (g : Fin M → Fin n) :
    (Finset.univ.filter fun y : Fin M → Fin n ↦
      (∀ i ∈ I, y i = g i) ∧ (∀ j ∉ I, y j ∉ V)).card = (n - V.card) ^ (M - I.card) := by
  classical
  rw [show (Finset.univ.filter fun y : Fin M → Fin n ↦
        (∀ i ∈ I, y i = g i) ∧ (∀ j ∉ I, y j ∉ V)).card =
      Fintype.card ({j : Fin M // j ∉ I} → {w : Fin n // w ∉ V}) by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun y hy j ↦ ⟨y j.val, (Finset.mem_filter.mp hy).2.2 j.val j.property⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun y₁ hy₁ y₂ hy₂ h ↦ funext fun j ↦ if hj : j ∈ I then
        ((Finset.mem_filter.mp hy₁).2.1 j hj).trans ((Finset.mem_filter.mp hy₂).2.1 j hj).symm
        else congrArg Subtype.val (congrFun h ⟨j, hj⟩))
      (fun f _ ↦ ⟨fun j ↦ if hj : j ∈ I then g j else (f ⟨j, hj⟩).val,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [hi],
          fun j hj ↦ by simp [hj, (f ⟨j, hj⟩).property]⟩,
        funext fun ⟨j, hj⟩ ↦ Subtype.ext (by simp [hj])⟩)]
  rw [Fintype.card_fun, card_sub_finset, card_sub_finset]

private theorem card_avoid_one {M n : ℕ} (v : Fin n) :
    (Finset.univ.filter fun y : Fin M → Fin n ↦
      (Finset.univ.filter fun i : Fin M ↦ y i = v).card = 0).card = (n - 1) ^ M := by
  classical
  rw [show (Finset.univ.filter fun y : Fin M → Fin n ↦
      (Finset.univ.filter fun i : Fin M ↦ y i = v).card = 0) =
      Finset.univ.filter fun y : Fin M → Fin n ↦
        (∀ i ∈ (∅ : Finset (Fin M)), y i = v) ∧
          (∀ j ∉ (∅ : Finset (Fin M)), y j ∉ ({v} : Finset (Fin n))) by
    ext y; simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff],
    card_fixed_avoid, Finset.card_singleton, Finset.card_empty, Nat.sub_zero]

private theorem card_avoid_two {M n : ℕ} {v₁ v₂ : Fin n} (hne : v₁ ≠ v₂) :
    (Finset.univ.filter fun y : Fin M → Fin n ↦
      (Finset.univ.filter fun i : Fin M ↦ y i = v₁).card = 0 ∧
      (Finset.univ.filter fun i : Fin M ↦ y i = v₂).card = 0).card = (n - 2) ^ M := by
  classical
  rw [show (Finset.univ.filter fun y : Fin M → Fin n ↦
      (Finset.univ.filter fun i : Fin M ↦ y i = v₁).card = 0 ∧
      (Finset.univ.filter fun i : Fin M ↦ y i = v₂).card = 0) =
      Finset.univ.filter fun y : Fin M → Fin n ↦
        (∀ i ∈ (∅ : Finset (Fin M)), y i = v₁) ∧
        (∀ j ∉ (∅ : Finset (Fin M)), y j ∉ ({v₁, v₂} : Finset (Fin n))) by
    ext y; simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_or, forall_and],
    card_fixed_avoid, Finset.card_pair hne, Finset.card_empty, Nat.sub_zero]

private theorem card_hit_one {M n : ℕ} (v : Fin n) :
    (Finset.univ.filter fun y : Fin M → Fin n ↦
      (Finset.univ.filter fun i : Fin M ↦ y i = v).card = 1).card = M * (n - 1) ^ (M - 1) := by
  classical
  have hpart : (Finset.univ.filter fun y : Fin M → Fin n ↦
      (Finset.univ.filter fun i : Fin M ↦ y i = v).card = 1) =
      (Finset.univ : Finset (Fin M)).biUnion fun i₀ ↦
        Finset.univ.filter fun y : Fin M → Fin n ↦ y i₀ = v ∧ ∀ j ≠ i₀, y j ≠ v := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.card_eq_one]
    constructor
    · rintro ⟨i₀, hi₀⟩
      have hm : i₀ ∈ Finset.univ.filter fun i : Fin M ↦ y i = v := by rw [hi₀]; simp
      exact ⟨i₀, (Finset.mem_filter.mp hm).2, fun j hj hEq ↦
        hj (Finset.mem_singleton.mp (by rw [← hi₀]; simp [hEq]))⟩
    · rintro ⟨i₀, h1, h2⟩; refine ⟨i₀, Finset.ext fun j ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj ↦ by_contra fun hne ↦ h2 j hne hj, fun hj ↦ hj ▸ h1⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin M)) : Set (Fin M))
      (fun i₀ ↦ Finset.univ.filter fun y : Fin M → Fin n ↦ y i₀ = v ∧ ∀ j ≠ i₀, y j ≠ v) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2 _ hne.symm h2.1
  rw [hpart, Finset.card_biUnion hdisj]
  have hterm : ∀ i₀ : Fin M,
      (Finset.univ.filter fun y : Fin M → Fin n ↦ y i₀ = v ∧ ∀ j ≠ i₀, y j ≠ v).card =
        (n - 1) ^ (M - 1) := fun i₀ ↦ by
    rw [show (Finset.univ.filter fun y : Fin M → Fin n ↦ y i₀ = v ∧ ∀ j ≠ i₀, y j ≠ v) =
        Finset.univ.filter fun y : Fin M → Fin n ↦
          (∀ i ∈ ({i₀} : Finset (Fin M)), y i = v) ∧
          (∀ j ∉ ({i₀} : Finset (Fin M)), y j ∉ ({v} : Finset (Fin n))) by ext y; simp,
      card_fixed_avoid, Finset.card_singleton, Finset.card_singleton]
  simp [hterm]

private theorem card_hit_two {M n : ℕ} {v₁ v₂ : Fin n} (hne : v₁ ≠ v₂) :
    (Finset.univ.filter fun y : Fin M → Fin n ↦
      (Finset.univ.filter fun i : Fin M ↦ y i = v₁).card = 1 ∧
      (Finset.univ.filter fun i : Fin M ↦ y i = v₂).card = 1).card =
      M * (M - 1) * (n - 2) ^ (M - 2) := by
  classical
  let P : Finset (Fin M × Fin M) := Finset.univ.offDiag
  have hpart : (Finset.univ.filter fun y : Fin M → Fin n ↦
      (Finset.univ.filter fun i : Fin M ↦ y i = v₁).card = 1 ∧
      (Finset.univ.filter fun i : Fin M ↦ y i = v₂).card = 1) =
      P.biUnion fun p ↦ Finset.univ.filter fun y : Fin M → Fin n ↦
        y p.1 = v₁ ∧ y p.2 = v₂ ∧ ∀ j, j ≠ p.1 → j ≠ p.2 → y j ≠ v₁ ∧ y j ≠ v₂ := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.card_eq_one, P, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩
      have h1 : y i₁ = v₁ := (Finset.mem_filter.mp (show i₁ ∈ _ by rw [hi₁]; simp)).2
      have h2 : y i₂ = v₂ := (Finset.mem_filter.mp (show i₂ ∈ _ by rw [hi₂]; simp)).2
      exact ⟨(i₁, i₂), fun heq : i₁ = i₂ ↦ hne (h1.symm.trans (heq ▸ h2)), h1, h2,
        fun j hj1 hj2 ↦ ⟨fun h ↦ hj1 (Finset.mem_singleton.mp (by rw [← hi₁]; simp [h])),
          fun h ↦ hj2 (Finset.mem_singleton.mp (by rw [← hi₂]; simp [h]))⟩⟩
    · rintro ⟨⟨i₁, i₂⟩, _, h1, h2, hrest⟩
      refine ⟨⟨i₁, Finset.ext fun j ↦ ?_⟩, ⟨i₂, Finset.ext fun j ↦ ?_⟩⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hj ↦ by_contra fun h1' ↦ if h2' : j = i₂ then hne (hj.symm.trans (h2' ▸ h2))
          else (hrest j h1' h2').1 hj, fun hj ↦ hj ▸ h1⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hj ↦ by_contra fun h2' ↦ if h1' : j = i₁ then hne ((h1' ▸ h1).symm.trans hj)
          else (hrest j h1' h2').2 hj, fun hj ↦ hj ▸ h2⟩
  have hdisj : Set.PairwiseDisjoint (P : Set (Fin M × Fin M))
      (fun p ↦ Finset.univ.filter fun y : Fin M → Fin n ↦
        y p.1 = v₁ ∧ y p.2 = v₂ ∧ ∀ j, j ≠ p.1 → j ≠ p.2 → y j ≠ v₁ ∧ y j ≠ v₂) :=
    fun p₁ _ p₂ _ hpne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hpne (Prod.ext
      (by_contra fun h1' ↦ if h12 : p₁.1 = p₂.2 then hne (h1.1.symm.trans (h12 ▸ h2.2.1))
        else (h2.2.2 p₁.1 h1' h12).1 h1.1)
      (by_contra fun h2' ↦ if h21 : p₁.2 = p₂.1 then hne ((h21 ▸ h2.1).symm.trans h1.2.1)
        else (h2.2.2 p₁.2 h21 h2').2 h1.2.1))
  rw [hpart, Finset.card_biUnion hdisj]
  have hterm : ∀ p ∈ P,
      (Finset.univ.filter fun y : Fin M → Fin n ↦
        y p.1 = v₁ ∧ y p.2 = v₂ ∧ ∀ j, j ≠ p.1 → j ≠ p.2 → y j ≠ v₁ ∧ y j ≠ v₂).card =
        (n - 2) ^ (M - 2) := fun p hp ↦ by
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    rw [show (Finset.univ.filter fun y : Fin M → Fin n ↦
          y p.1 = v₁ ∧ y p.2 = v₂ ∧ ∀ j, j ≠ p.1 → j ≠ p.2 → y j ≠ v₁ ∧ y j ≠ v₂) =
        Finset.univ.filter fun y : Fin M → Fin n ↦
          (∀ i ∈ ({p.1, p.2} : Finset (Fin M)), y i = if i = p.1 then v₁ else v₂) ∧
          (∀ j ∉ ({p.1, p.2} : Finset (Fin M)), y j ∉ ({v₁, v₂} : Finset (Fin n))) by
        ext y; simp [hpne.symm, and_assoc],
      card_fixed_avoid, Finset.card_pair hne, Finset.card_pair hpne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.offDiag_card,
    Finset.card_univ, Fintype.card_fin, show M * M - M = M * (M - 1) by
      rw [Nat.mul_sub_left_distrib, mul_one]]

private theorem sum_sub_sq_eq {α : Type*} [Fintype α] (f : α → ℕ) (μ : ℝ) :
    ∑ a : α, ((f a : ℝ) - μ) ^ 2 =
      (∑ a : α, (f a : ℝ) * ((f a : ℝ) - 1)) + (∑ a : α, (f a : ℝ)) -
      2 * μ * (∑ a : α, (f a : ℝ)) + (Fintype.card α : ℝ) * μ ^ 2 := by
  have hpt : ∀ a : α, ((f a : ℝ) - μ) ^ 2 =
      (f a : ℝ) * ((f a : ℝ) - 1) + (f a : ℝ) - 2 * μ * (f a : ℝ) + μ ^ 2 := fun _ ↦ by ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem sum_fall2_cast {α : Type*} [Fintype α] (f : α → ℕ) :
    (∑ a : α, ((f a : ℝ) * ((f a : ℝ) - 1))) = ((∑ a : α, f a * (f a - 1) : ℕ) : ℝ) := by
  rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  cases h : f a with | zero => simp | succ c => simp [Nat.cast_succ]

private theorem sum_offDiag_bins_eq {M n c : ℕ} :
    ∑ y : Fin M → Fin n,
        (Finset.univ.filter fun v : Fin n ↦
          (Finset.univ.filter fun i : Fin M ↦ y i = v).card = c).card *
        ((Finset.univ.filter fun v : Fin n ↦
          (Finset.univ.filter fun i : Fin M ↦ y i = v).card = c).card - 1) =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (Finset.univ.filter fun y : Fin M → Fin n ↦
          (Finset.univ.filter fun i : Fin M ↦ y i = p.1).card = c ∧
          (Finset.univ.filter fun i : Fin M ↦ y i = p.2).card = c).card := by
  have hpt : ∀ y : Fin M → Fin n,
      (Finset.univ.filter fun v : Fin n ↦
          (Finset.univ.filter fun i : Fin M ↦ y i = v).card = c).card *
        ((Finset.univ.filter fun v : Fin n ↦
          (Finset.univ.filter fun i : Fin M ↦ y i = v).card = c).card - 1) =
      ((Finset.univ : Finset (Fin n)).offDiag.filter fun p ↦
        (Finset.univ.filter fun i : Fin M ↦ y i = p.1).card = c ∧
        (Finset.univ.filter fun i : Fin M ↦ y i = p.2).card = c).card := fun y ↦ by
    rw [show (Finset.univ : Finset (Fin n)).offDiag.filter (fun p ↦
        (Finset.univ.filter fun i : Fin M ↦ y i = p.1).card = c ∧
        (Finset.univ.filter fun i : Fin M ↦ y i = p.2).card = c) =
        (Finset.univ.filter fun v : Fin n ↦
          (Finset.univ.filter fun i : Fin M ↦ y i = v).card = c).offDiag by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      tauto, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  simp_rw [hpt, Finset.card_filter]; rw [Finset.sum_comm]

/-- Variance bound for the number of empty bins under uniform `Fin M → Fin n` (`2 ≤ n`). -/
theorem binsZero_var_le {M n : ℕ} (hn : 2 ≤ n) :
    let μ₀ : ℝ := (n : ℝ) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ M
    ∑ y : Fin M → Fin n, ((binsZero y : ℝ) - μ₀) ^ 2 ≤ (n : ℝ) ^ M * (n : ℝ) := by
  intro μ₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum1 : ∑ y : Fin M → Fin n, (binsZero y : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ M := by
    exact_mod_cast (show ∑ y : Fin M → Fin n, binsZero y = n * (n - 1) ^ M by
      simp_rw [binsZero_def, Finset.card_filter]; rw [Finset.sum_comm]
      simp_rw [← Finset.card_filter]; rw [Finset.sum_congr rfl fun v _ ↦ card_avoid_one v]; simp)
  have hsum2 : ∑ y : Fin M → Fin n, ((binsZero y : ℝ) * ((binsZero y : ℝ) - 1)) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ^ M := by
    have hnat : ∑ y : Fin M → Fin n, binsZero y * (binsZero y - 1) = n * (n - 1) * (n - 2) ^ M := by
      simp_rw [binsZero_def]; rw [sum_offDiag_bins_eq]
      rw [Finset.sum_congr rfl fun p hp ↦ card_avoid_two (Finset.mem_offDiag.mp hp).2.2,
        Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        show n * n - n = n * (n - 1) by rw [Nat.mul_sub_left_distrib, mul_one]]
    rw [sum_fall2_cast, hnat]; push_cast; ring
  have hcard : (Fintype.card (Fin M → Fin n) : ℝ) = (n : ℝ) ^ M := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  have hμ_eq : (n : ℝ) ^ M * μ₀ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ M := by
    dsimp [μ₀]; rw [div_pow]; field_simp [hn_pos.ne']
  have hneg : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ^ M ≤ (n : ℝ) ^ M * μ₀ ^ 2 := by
    have hprod_le : ((n - 2 : ℕ) : ℝ) * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn]; push_cast; nlinarith
    refine le_of_mul_le_mul_left ?_ (pow_pos hn_pos M)
    rw [show (n : ℝ) ^ M * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ^ M) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) * (n : ℝ)) ^ M by rw [mul_pow]; ring,
      show (n : ℝ) ^ M * ((n : ℝ) ^ M * μ₀ ^ 2) = (n : ℝ) * (n : ℝ) * (((n - 1 : ℕ) : ℝ) ^ 2) ^ M by
        rw [show (n : ℝ) ^ M * ((n : ℝ) ^ M * μ₀ ^ 2) = ((n : ℝ) ^ M * μ₀) ^ 2 by ring,
          hμ_eq, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 M]; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n 1)) hn_pos.le)
      (pow_le_pow_left₀ (by positivity) hprod_le M) (by positivity) (by positivity)
  have hterm1 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ M ≤ (n : ℝ) ^ M * (n : ℝ) := by
    rw [mul_comm ((n : ℝ) ^ M)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n 1)) M) hn_pos.le
  rw [sum_sub_sq_eq, hcard, hsum1, hsum2, ← hμ_eq]; linarith

/-- Variance bound for the number of singleton bins under uniform `Fin M → Fin n` (`2 ≤ n`). -/
theorem binsOne_var_le {M n : ℕ} (hn : 2 ≤ n) :
    let μ₁ : ℝ := if M = 0 then 0 else (M : ℝ) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (M - 1)
    ∑ y : Fin M → Fin n, ((binsOne y : ℝ) - μ₁) ^ 2 ≤
      (n : ℝ) ^ M * ((M : ℝ) + (M : ℝ) ^ 2 / (n : ℝ)) := by
  intro μ₁; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases M with _ | _ | M'
  · have hz : ∀ y : Fin 0 → Fin n, binsOne y = 0 := fun y ↦ by
      rw [binsOne_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v _; simp
    simp [μ₁, hz]
  · have ho : ∀ y : Fin 1 → Fin n, binsOne y = 1 := fun y ↦ by
      rw [binsOne_def, Finset.card_eq_one]; refine ⟨y 0, Finset.ext fun v ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [Finset.card_filter, Fin.sum_univ_one]; split_ifs with h
      · exact ⟨fun _ ↦ h.symm, fun _ ↦ rfl⟩
      · exact ⟨fun h0 ↦ by simp at h0, fun hv ↦ absurd hv.symm h⟩
    simp only [ho, show μ₁ = 1 by simp [μ₁], Nat.cast_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]; positivity
  · set M := M' + 2
    have hμ_def : μ₁ = (M : ℝ) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (M - 1) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have hsum1 : ∑ y : Fin M → Fin n, (binsOne y : ℝ) =
        (n : ℝ) * (M : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (M - 1) := by
      have hr : (∑ y : Fin M → Fin n, (binsOne y : ℝ)) =
          ((n * (M * (n - 1) ^ (M - 1)) : ℕ) : ℝ) := by
        exact_mod_cast (show ∑ y : Fin M → Fin n, binsOne y = n * (M * (n - 1) ^ (M - 1)) by
          simp_rw [binsOne_def, Finset.card_filter]; rw [Finset.sum_comm]
          simp_rw [← Finset.card_filter]; rw [Finset.sum_congr rfl fun v _ ↦ card_hit_one v]; simp)
      rw [hr]; push_cast; ring
    have hsum2 : ∑ y : Fin M → Fin n, ((binsOne y : ℝ) * ((binsOne y : ℝ) - 1)) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (M : ℝ) * ((M - 1 : ℕ) : ℝ) *
          ((n - 2 : ℕ) : ℝ) ^ (M - 2) := by
      have hnat : ∑ y : Fin M → Fin n, binsOne y * (binsOne y - 1) =
          n * (n - 1) * (M * (M - 1) * (n - 2) ^ (M - 2)) := by
        simp_rw [binsOne_def]; rw [sum_offDiag_bins_eq]
        rw [Finset.sum_congr rfl fun p hp ↦ card_hit_two (Finset.mem_offDiag.mp hp).2.2,
          Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          show n * n - n = n * (n - 1) by rw [Nat.mul_sub_left_distrib, mul_one]]
      rw [sum_fall2_cast, hnat]; push_cast; ring
    have hcard : (Fintype.card (Fin M → Fin n) : ℝ) = (n : ℝ) ^ M := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
    have hsplit : (n : ℝ) ^ M = (n : ℝ) * (n : ℝ) ^ (M - 1) := by
      rw [← pow_succ', show M - 1 + 1 = M by omega]
    have hμ_eq : (n : ℝ) ^ M * μ₁ = (n : ℝ) * (M : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (M - 1) := by
      rw [hμ_def, div_pow, hsplit]; field_simp [hn_pos.ne']
    have hterm1 : (n : ℝ) * (M : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (M - 1) ≤ (n : ℝ) ^ M * (M : ℝ) := by
      have hpow : ((n - 1 : ℕ) : ℝ) ^ (M - 1) ≤ (n : ℝ) ^ (M - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n 1)) (M - 1)
      rw [hsplit]; nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (n : ℝ) * M)]
    have hterm2 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (M : ℝ) * ((M - 1 : ℕ) : ℝ) *
        ((n - 2 : ℕ) : ℝ) ^ (M - 2) - (n : ℝ) ^ M * μ₁ ^ 2 ≤
        (n : ℝ) ^ M * ((M : ℝ) ^ 2 / (n : ℝ)) := by
      have hprod_le : ((n - 2 : ℕ) : ℝ) * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn]; push_cast; nlinarith
      refine le_of_mul_le_mul_left ?_ (pow_pos hn_pos (M - 2))
      have hbound1 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (M : ℝ) * ((M - 1 : ℕ) : ℝ) *
          (((n - 2 : ℕ) : ℝ) * (n : ℝ)) ^ (M - 2) ≤
          (n : ℝ) * (M : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ (2 * (M - 2) + 1) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le M 1))
          (by positivity : 0 ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (M : ℝ)))
          (pow_le_pow_left₀ (by positivity) hprod_le (M - 2)) (by positivity)
          (by positivity)).trans_eq (by rw [← pow_mul, pow_succ]; ring)
      rw [mul_sub,
        show (n : ℝ) ^ (M - 2) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (M : ℝ) * ((M - 1 : ℕ) : ℝ) *
            ((n - 2 : ℕ) : ℝ) ^ (M - 2)) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (M : ℝ) *
            ((M - 1 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) * (n : ℝ)) ^ (M - 2) by rw [mul_pow]; ring,
        show (n : ℝ) ^ (M - 2) * ((n : ℝ) ^ M * μ₁ ^ 2) =
            ((n - 1 : ℕ) : ℝ) * (M : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ (2 * (M - 2) + 1) by
          rw [hμ_def, mul_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, ← mul_assoc,
            show (n : ℝ) ^ (M - 2) * (n : ℝ) ^ M = (n : ℝ) ^ ((M - 1) * 2) by
              rw [← pow_add]; congr 1; omega,
            show ((n - 1 : ℕ) : ℝ) ^ ((M - 1) * 2) =
              ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (2 * (M - 2) + 1) by
              rw [← pow_succ']; congr 1; omega]; field_simp [hn_pos.ne'],
        show (n : ℝ) ^ (M - 2) * ((n : ℝ) ^ M * ((M : ℝ) ^ 2 / (n : ℝ))) =
            (M : ℝ) ^ 2 * (n : ℝ) ^ (2 * (M - 2) + 1) by
          rw [← mul_assoc, show (n : ℝ) ^ (M - 2) * (n : ℝ) ^ M =
              (n : ℝ) * (n : ℝ) ^ (2 * (M - 2) + 1) by rw [← pow_add, ← pow_succ']; congr 1; omega]
          field_simp [hn_pos.ne']]
      have hdiff_n : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      have hpow_le_n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n 1)) (2 * (M - 2) + 1))
        (sq_nonneg (M : ℝ))
      have hsub_id : (n : ℝ) * (M : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ (2 * (M - 2) + 1) -
          ((n - 1 : ℕ) : ℝ) * (M : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ (2 * (M - 2) + 1) =
          (M : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ (2 * (M - 2) + 1) := by
        rw [← sub_mul, ← sub_mul, hdiff_n, one_mul]
      linarith
    rw [sum_sub_sq_eq, hcard, hsum1, hsum2, ← hμ_eq, mul_add]; linarith

private theorem abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (M : ℕ) : |a ^ M - b ^ M| ≤ (M : ℝ) * |a - b| := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m by ring,
      Nat.cast_succ]
    have h1 : |a * (a ^ m - b ^ m)| ≤ |a ^ m - b ^ m| := by
      rw [abs_mul, abs_of_nonneg ha0]; exact mul_le_of_le_one_left (abs_nonneg _) ha1
    have h2 : |(a - b) * b ^ m| ≤ |a - b| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hb0 m)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hb0 hb1)
    linarith [abs_add_le (a * (a ^ m - b ^ m)) ((a - b) * b ^ m)]

/-- Finite-sample Poisson approximation `|((n - 1) / n)^M - exp (-M / n)| ≤ k / n` for
`1 ≤ n` and `M ≤ k * n`. -/
theorem abs_one_sub_inv_pow_sub_exp_le {M n k : ℕ} (hn : 1 ≤ n) (hM : M ≤ k * n) :
    |(((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ M - Real.exp (-(M : ℝ) / (n : ℝ))| ≤ (k : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := 1 / (n : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
  have ha_eq : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - x := by
    rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hn_pos.ne']
  have hb_eq : Real.exp (-(M : ℝ) / (n : ℝ)) = (Real.exp (-x)) ^ M := by
    rw [← Real.exp_natCast_mul]; congr 1; dsimp [x]; ring
  have hexp_ub : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos x)).mpr (by
      have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have h3 : 0 ≤ 1 - x + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
      nlinarith [mul_le_mul_of_nonneg_left h1 h3])
  have hab : |(1 - x) - Real.exp (-x)| ≤ x ^ 2 := abs_le.mpr
    ⟨by linarith, by linarith [Real.add_one_le_exp (-x), sq_nonneg x]⟩
  have hM_le : (M : ℝ) ≤ (k : ℝ) * (n : ℝ) := by exact_mod_cast hM
  rw [ha_eq, hb_eq]
  exact ((abs_pow_sub_pow_le (by linarith) (by linarith) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith)) M).trans (mul_le_mul_of_nonneg_left hab
      (Nat.cast_nonneg _))).trans ((mul_le_mul_of_nonneg_right hM_le (sq_nonneg x)).trans_eq
        (by dsimp [x]; field_simp [hn_pos.ne']))

private def restrictSuffix {N n t : ℕ} (π : Equiv.Perm (Fin N)) (ht : t ≤ N)
    (x : Fin N → Fin n) : Fin (N - t) → Fin n :=
  fun q ↦ x (π ⟨t + q.val, by omega⟩)

private theorem aliveDeg_suffixSet_eq_restrict {N n t : ℕ} (π : Equiv.Perm (Fin N)) (ht : t ≤ N)
    (x : Fin N → Fin n) (v : Fin n) :
    aliveDeg x (suffixSet π t) v =
      (Finset.univ.filter fun q : Fin (N - t) ↦ restrictSuffix π ht x q = v).card := by
  rw [aliveDeg_def]
  refine Finset.card_bij
    (fun i hi ↦ ⟨(π.symm i).val - t, by
      have := (mem_suffixSet π t i).mp (Finset.mem_filter.mp hi).1; have := (π.symm i).isLt; omega⟩)
    (fun i hi ↦ by
      have hge := (mem_suffixSet π t i).mp (Finset.mem_filter.mp hi).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; dsimp [restrictSuffix]
      rw [show (⟨t + ((π.symm i).val - t), by have := (π.symm i).isLt; omega⟩ : Fin N) =
          π.symm i from Fin.ext (by dsimp; omega),
        π.apply_symm_apply, (Finset.mem_filter.mp hi).2])
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have := (mem_suffixSet π t i₁).mp (Finset.mem_filter.mp hi₁).1
      have := (mem_suffixSet π t i₂).mp (Finset.mem_filter.mp hi₂).1
      have hv := congrArg Fin.val h; dsimp at hv; exact π.symm.injective (Fin.ext (by omega)))
    (fun q hq ↦ ⟨π ⟨t + q.val, by omega⟩, Finset.mem_filter.mpr
      ⟨(mem_suffixSet π t _).mpr (by simp), (Finset.mem_filter.mp hq).2⟩, Fin.ext (by simp)⟩)

private theorem suffixHeavyVerts_add_bins {N n t : ℕ} (π : Equiv.Perm (Fin N)) (ht : t ≤ N)
    (x : Fin N → Fin n) :
    suffixHeavyVerts x π t + binsZero (restrictSuffix π ht x) + binsOne (restrictSuffix π ht x) =
      n := by
  rw [suffixHeavyVerts_def, binsZero_def, binsOne_def]
  simp_rw [aliveDeg_suffixSet_eq_restrict π ht x, Finset.card_filter, ← Finset.sum_add_distrib]
  trans ∑ _v : Fin n, 1
  · refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> omega
  · simp

private theorem suffixHeavyHalfEdges_add_binsOne {N n t : ℕ} (π : Equiv.Perm (Fin N)) (ht : t ≤ N)
    (x : Fin N → Fin n) :
    suffixHeavyHalfEdges x π t + binsOne (restrictSuffix π ht x) = N - t := by
  rw [suffixHeavyHalfEdges_def, binsOne_def]; simp_rw [aliveDeg_suffixSet_eq_restrict π ht x]
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  trans ∑ v : Fin n, (Finset.univ.filter fun q : Fin (N - t) ↦ restrictSuffix π ht x q = v).card
  · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega
  · rw [← Finset.card_biUnion (fun _ _ _ _ huv ↦
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ huv (h1.symm.trans h2)),
      show (Finset.univ : Finset (Fin n)).biUnion
          (fun v ↦ Finset.univ.filter fun q : Fin (N - t) ↦ restrictSuffix π ht x q = v) =
          Finset.univ by ext q; simp, Finset.card_univ, Fintype.card_fin]

private theorem card_filter_restrictSuffix {N n t : ℕ} (π : Equiv.Perm (Fin N)) (ht : t ≤ N)
    (P : (Fin (N - t) → Fin n) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : Fin N → Fin n ↦ P (restrictSuffix π ht x)).card =
      n ^ t * (Finset.univ.filter P).card := by
  classical
  let e : (Fin N → Fin n) ≃ (Fin t → Fin n) × (Fin (N - t) → Fin n) :=
    { toFun := fun x ↦ (fun a ↦ x (π ⟨a.val, by omega⟩), restrictSuffix π ht x)
      invFun := fun p i ↦ if h : (π.symm i).val < t then p.1 ⟨(π.symm i).val, h⟩
        else p.2 ⟨(π.symm i).val - t, by have := (π.symm i).isLt; omega⟩
      left_inv := fun x ↦ funext fun i ↦ by
        dsimp [restrictSuffix]; split_ifs with h
        · congr 1; exact (congrArg π (Fin.ext rfl)).trans (π.apply_symm_apply i)
        · congr 1; exact (congrArg π (Fin.ext (by dsimp; omega))).trans (π.apply_symm_apply i)
      right_inv := fun ⟨f, g⟩ ↦ Prod.ext
        (funext fun a ↦ by
          have ha : (π.symm (π ⟨a.val, by omega⟩)).val < t := by simp [a.isLt]
          simp only [dite_eq_left_of_eq_true (eq_true ha)]; congr 1; exact Fin.ext (by simp))
        (funext fun q ↦ by
          dsimp [restrictSuffix]; have hq : ¬ (π.symm (π ⟨t + q.val, by omega⟩)).val < t := by simp
          simp only [dite_eq_right_of_eq_false (eq_false hq)]; congr 1; exact Fin.ext (by simp)) }
  rw [show (Finset.univ.filter fun x : Fin N → Fin n ↦ P (restrictSuffix π ht x)).card =
      ((Finset.univ : Finset (Fin t → Fin n)) ×ˢ (Finset.univ.filter P)).card by
    refine Finset.card_bij (fun x _ ↦ e x)
      (fun x hx ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun p hp ↦ ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [show restrictSuffix π ht (e.symm p) = p.2 from congrArg Prod.snd (e.apply_symm_apply p)]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2⟩, e.apply_symm_apply p⟩)]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private theorem binsOne_mean_bias_le {M n k : ℕ} (hn : 1 ≤ n) (hM : M ≤ k * n) :
    let μ₁ : ℝ := if M = 0 then 0 else (M : ℝ) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (M - 1)
    |μ₁ - (M : ℝ) * Real.exp (-((M : ℝ) / (n : ℝ)))| ≤ (k : ℝ) * ((k : ℝ) + 1) := by
  intro μ₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hM0 : M = 0
  · simp only [μ₁, hM0, ↓reduceIte, Nat.cast_zero, zero_mul, sub_zero, abs_zero]; positivity
  · have h1 := abs_one_sub_inv_pow_sub_exp_le hn (le_trans (Nat.sub_le M 1) hM)
    have h2 : |Real.exp (-((M - 1 : ℕ) : ℝ) / (n : ℝ)) - Real.exp (-(M : ℝ) / (n : ℝ))| ≤
        1 / (n : ℝ) := by
      rw [show Real.exp (-((M - 1 : ℕ) : ℝ) / (n : ℝ)) - Real.exp (-(M : ℝ) / (n : ℝ)) =
          Real.exp (-((M - 1 : ℕ) : ℝ) / (n : ℝ)) * (1 - Real.exp (-(1 / (n : ℝ)))) by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hM0)]; simp; ring, abs_mul,
          abs_of_pos (Real.exp_pos _)]
      have hd_nn : 0 ≤ 1 - Real.exp (-(1 / (n : ℝ))) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      rw [abs_of_nonneg hd_nn]
      exact (mul_le_of_le_one_left hd_nn (Real.exp_le_one_iff.mpr
        (by rw [neg_div]; exact neg_nonpos.mpr (by positivity)))).trans
        (by linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))])
    have htri : |(((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (M - 1) - Real.exp (-(M : ℝ) / (n : ℝ))| ≤
        ((k : ℝ) + 1) / (n : ℝ) := by
      have hsp := abs_add_le
        ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (M - 1) - Real.exp (-((M - 1 : ℕ) : ℝ) / (n : ℝ)))
        (Real.exp (-((M - 1 : ℕ) : ℝ) / (n : ℝ)) - Real.exp (-(M : ℝ) / (n : ℝ)))
      rw [sub_add_sub_cancel] at hsp
      linarith [show (k : ℝ) / (n : ℝ) + 1 / (n : ℝ) = ((k : ℝ) + 1) / (n : ℝ) by ring]
    rw [show μ₁ - (M : ℝ) * Real.exp (-((M : ℝ) / (n : ℝ))) =
        (M : ℝ) * ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (M - 1) - Real.exp (-(M : ℝ) / (n : ℝ))) by
      dsimp [μ₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hM0, neg_div]; ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hM_real : (M : ℝ) ≤ (k : ℝ) * (n : ℝ) := by exact_mod_cast hM
    exact (mul_le_mul hM_real htri (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [hn_pos.ne'])

private theorem chebyshev_card_le {α : Type*} [Fintype α] (f : α → ℝ) (μ t : ℝ) (ht : 0 ≤ t) :
    ((Finset.univ.filter fun a : α ↦ t ≤ |f a - μ|).card : ℝ) * t ^ 2 ≤
      ∑ a : α, (f a - μ) ^ 2 := by
  classical
  calc ((Finset.univ.filter fun a : α ↦ t ≤ |f a - μ|).card : ℝ) * t ^ 2
      = ∑ _a ∈ Finset.univ.filter fun a : α ↦ t ≤ |f a - μ|, t ^ 2 := by simp
    _ ≤ ∑ a ∈ Finset.univ.filter fun a : α ↦ t ≤ |f a - μ|, (f a - μ) ^ 2 :=
        Finset.sum_le_sum fun a ha ↦ by
          rw [← sq_abs (f a - μ)]; exact pow_le_pow_left₀ ht (Finset.mem_filter.mp ha).2 2
    _ ≤ ∑ a : α, (f a - μ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Uniform Chebyshev bound for the heavy-vertex and heavy-half-edge counts of `suffixSet π t`
under uniform `(x, π) : (Fin N → Fin n) × Equiv.Perm (Fin N)`. -/
theorem suffixHeavy_chebyshev_le {N n k t : ℕ} (hn : 2 ≤ n) (hN : N ≤ k * n) (ht : t ≤ N)
    {η : ℝ} (hη : 0 < η) (hbias : 4 * ((k : ℝ) + (k : ℝ) * ((k : ℝ) + 1)) ≤ η * (n : ℝ)) :
    let μ : ℝ := ((N - t : ℕ) : ℝ) / (n : ℝ)
    ((Finset.univ.filter fun p : (Fin N → Fin n) × Equiv.Perm (Fin N) ↦
      η * (n : ℝ) ≤ |(suffixHeavyVerts p.1 p.2 t : ℝ) -
        (n : ℝ) * (1 - Real.exp (-μ) - μ * Real.exp (-μ))| ∨
      η * (n : ℝ) ≤ |(suffixHeavyHalfEdges p.1 p.2 t : ℝ) -
        (n : ℝ) * μ * (1 - Real.exp (-μ))|).card : ℝ) /
      ((n : ℝ) ^ N * (N.factorial : ℝ)) ≤
      (16 * (1 + (k : ℝ) + (k : ℝ) ^ 2) / η ^ 2) / (n : ℝ) := by
  intro μ; classical
  set M := N - t; have hM_le : M ≤ k * n := le_trans (Nat.sub_le N t) hN
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hηn_pos : 0 < η * (n : ℝ) := mul_pos hη hn_pos
  have hμ_mul : (n : ℝ) * μ = (M : ℝ) := by dsimp [μ, M]; field_simp [hn_pos.ne']
  set μ₀ : ℝ := (n : ℝ) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ M
  set μ₁ : ℝ := if M = 0 then 0 else (M : ℝ) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (M - 1)
  have hbias0 : |μ₀ - (n : ℝ) * Real.exp (-μ)| ≤ (k : ℝ) := by
    rw [show μ₀ - (n : ℝ) * Real.exp (-μ) =
        (n : ℝ) * ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ M - Real.exp (-(M : ℝ) / (n : ℝ))) by
      dsimp [μ₀, μ, M]; rw [neg_div]; ring, abs_mul, abs_of_pos hn_pos]
    exact (mul_le_mul_of_nonneg_left (abs_one_sub_inv_pow_sub_exp_le (by omega) hM_le)
      hn_pos.le).trans_eq (mul_div_cancel₀ _ hn_pos.ne')
  have hbias1 : |μ₁ - (M : ℝ) * Real.exp (-μ)| ≤ (k : ℝ) * ((k : ℝ) + 1) :=
    binsOne_mean_bias_le (by omega : 1 ≤ n) hM_le
  let BadY : (Fin M → Fin n) → Prop := fun y ↦
    (η / 4) * (n : ℝ) ≤ |(binsZero y : ℝ) - μ₀| ∨ (η / 4) * (n : ℝ) ≤ |(binsOne y : ℝ) - μ₁|
  let BadP : (Fin N → Fin n) × Equiv.Perm (Fin N) → Prop := fun p ↦
    η * (n : ℝ) ≤ |(suffixHeavyVerts p.1 p.2 t : ℝ) -
        (n : ℝ) * (1 - Real.exp (-μ) - μ * Real.exp (-μ))| ∨
    η * (n : ℝ) ≤ |(suffixHeavyHalfEdges p.1 p.2 t : ℝ) - (n : ℝ) * μ * (1 - Real.exp (-μ))|
  have hbad_imp : ∀ p, BadP p → BadY (restrictSuffix p.2 ht p.1) := fun ⟨x, π⟩ hbad ↦ by
    set y := restrictSuffix π ht x; by_contra hnot; dsimp [BadY] at hnot; push Not at hnot
    obtain ⟨h0, h1⟩ := hnot
    have hV : (suffixHeavyVerts x π t : ℝ) + (binsZero y : ℝ) + (binsOne y : ℝ) = (n : ℝ) := by
      exact_mod_cast suffixHeavyVerts_add_bins π ht x
    have hH : (suffixHeavyHalfEdges x π t : ℝ) + (binsOne y : ℝ) = (M : ℝ) := by
      exact_mod_cast suffixHeavyHalfEdges_add_binsOne π ht x
    rw [abs_le] at hbias0 hbias1; rw [abs_lt] at h0 h1
    rcases hbad with hv | hh
    · have hV_eq : (suffixHeavyVerts x π t : ℝ) -
          (n : ℝ) * (1 - Real.exp (-μ) - μ * Real.exp (-μ)) =
          -((binsZero y : ℝ) - μ₀) - (μ₀ - (n : ℝ) * Real.exp (-μ)) -
          ((binsOne y : ℝ) - μ₁) - (μ₁ - (M : ℝ) * Real.exp (-μ)) := by
        linear_combination hV + Real.exp (-μ) * hμ_mul
      have : |(suffixHeavyVerts x π t : ℝ) - (n : ℝ) * (1 - Real.exp (-μ) - μ * Real.exp (-μ))| <
          η * (n : ℝ) := by rw [hV_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    · have hH_eq : (suffixHeavyHalfEdges x π t : ℝ) - (n : ℝ) * μ * (1 - Real.exp (-μ)) =
          -((binsOne y : ℝ) - μ₁) - (μ₁ - (M : ℝ) * Real.exp (-μ)) := by
        linear_combination hH - (1 - Real.exp (-μ)) * hμ_mul
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : |(suffixHeavyHalfEdges x π t : ℝ) - (n : ℝ) * μ * (1 - Real.exp (-μ))| <
          η * (n : ℝ) := by rw [hH_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
  have hchebY : ((Finset.univ.filter BadY).card : ℝ) / (n : ℝ) ^ M ≤
      (16 * (1 + (k : ℝ) + (k : ℝ) ^ 2) / η ^ 2) / (n : ℝ) := by
    let S0 := Finset.univ.filter fun y : Fin M → Fin n ↦ (η / 4) * (n : ℝ) ≤ |(binsZero y : ℝ) - μ₀|
    let S1 := Finset.univ.filter fun y : Fin M → Fin n ↦ (η / 4) * (n : ℝ) ≤ |(binsOne y : ℝ) - μ₁|
    have hcard_le : ((Finset.univ.filter BadY).card : ℝ) ≤ (S0.card : ℝ) + (S1.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card fun y hy ↦ by
        rcases (Finset.mem_filter.mp hy).2 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).trans
        (Finset.card_union_le S0 S1)
    have hS0 : (S0.card : ℝ) * ((η / 4) * (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ M * (n : ℝ) :=
      (chebyshev_card_le (fun y : Fin M → Fin n ↦ (binsZero y : ℝ)) μ₀ _ (by positivity)).trans
        (binsZero_var_le hn)
    have hS1 : (S1.card : ℝ) * ((η / 4) * (n : ℝ)) ^ 2 ≤
        (n : ℝ) ^ M * (((k : ℝ) + (k : ℝ) ^ 2) * (n : ℝ)) := by
      have hM_real : (M : ℝ) ≤ (k : ℝ) * (n : ℝ) := by exact_mod_cast hM_le
      have hsq : (M : ℝ) ^ 2 / (n : ℝ) ≤ (k : ℝ) ^ 2 * (n : ℝ) := by
        rw [div_le_iff₀ hn_pos]; nlinarith [sq_nonneg ((k : ℝ) * (n : ℝ))]
      exact ((chebyshev_card_le (fun y : Fin M → Fin n ↦ (binsOne y : ℝ)) μ₁ _
        (by positivity)).trans (binsOne_var_le hn)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hthr_pos : 0 < ((η / 4) * (n : ℝ)) ^ 2 := sq_pos_of_pos (by positivity)
    have hsum_S : ((S0.card : ℝ) + (S1.card : ℝ)) * ((η / 4) * (n : ℝ)) ^ 2 ≤
        (n : ℝ) ^ M * ((1 + (k : ℝ) + (k : ℝ) ^ 2) * (n : ℝ)) := by linarith
    rw [div_le_iff₀ (pow_pos hn_pos M)]
    exact ((le_div_iff₀ hthr_pos).mpr
      ((mul_le_mul_of_nonneg_right hcard_le hthr_pos.le).trans hsum_S)).trans
      (le_of_eq (by field_simp [hn_pos.ne', hη.ne']; ring))
  have hprod_le : ((Finset.univ.filter BadP).card : ℝ) ≤
      (N.factorial : ℝ) * ((n : ℝ) ^ t * ((Finset.univ.filter BadY).card : ℝ)) := by
    exact_mod_cast (Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hbad_imp p (Finset.mem_filter.mp hp).2⟩).trans_eq (by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [← Finset.card_filter,
        card_filter_restrictSuffix _ ht BadY]; simp [Fintype.card_perm])
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  refine (div_le_div_of_nonneg_right hprod_le (by positivity)).trans ((le_of_eq ?_).trans hchebY)
  rw [show (n : ℝ) ^ N = (n : ℝ) ^ t * (n : ℝ) ^ M by rw [← pow_add, show t + M = N by omega],
    mul_comm (N.factorial : ℝ), mul_div_mul_right _ _ hfac_pos.ne',
    mul_div_mul_left _ _ (pow_ne_zero t hn_pos.ne')]

end BallsInBins

/-! ### 2. Elementary Lipschitz bounds, monotonicity, and grid helpers -/

section GridHelpers

private noncomputable def vProf (u : ℝ) : ℝ := 1 - Real.exp (-u) - u * Real.exp (-u)

private noncomputable def hProf (u : ℝ) : ℝ := u * (1 - Real.exp (-u))

private theorem abs_mul_sub_mul_le {s a b c : ℝ} (hs : 0 ≤ s) (h : |a - b| ≤ c) :
    |s * a - s * b| ≤ s * c := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_left h hs

private theorem abs_vProf_sub_le {u₁ u₂ : ℝ} (h1 : 0 ≤ u₁) (h2 : 0 ≤ u₂) :
    |vProf u₁ - vProf u₂| ≤ |u₁ - u₂| := by
  wlog h12 : u₁ ≤ u₂ generalizing u₁ u₂
  · rw [abs_sub_comm, abs_sub_comm u₁ u₂]; exact this h2 h1 (le_of_not_ge h12)
  set d := u₂ - u₁; have hd : 0 ≤ d := sub_nonneg.mpr h12
  have he1 : Real.exp (-u₁) = Real.exp (-u₂) * Real.exp d := by rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-u₂) = Real.exp (-u₁) * Real.exp (-d) := by
    rw [← Real.exp_add]; congr 1; ring
  have hge : 0 ≤ vProf u₂ - vProf u₁ := by
    rw [show vProf u₂ - vProf u₁ = Real.exp (-u₂) * (Real.exp d - 1 - d + u₁ * (Real.exp d - 1)) by
      dsimp [vProf]; rw [he1]; dsimp [d]; ring]
    exact mul_nonneg (Real.exp_pos _).le (by nlinarith [Real.add_one_le_exp d])
  have hle : vProf u₂ - vProf u₁ ≤ d := by
    rw [show vProf u₂ - vProf u₁ =
        Real.exp (-u₁) * (1 + u₁) * (1 - Real.exp (-d)) - d * Real.exp (-u₂) by
      dsimp [vProf]; rw [he2]; dsimp [d]; ring]
    have hpr : Real.exp (-u₁) * Real.exp u₁ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hu1 : Real.exp (-u₁) * (1 + u₁) ≤ 1 := by
      nlinarith [Real.add_one_le_exp u₁, Real.exp_pos (-u₁)]
    have hd_nn : 0 ≤ 1 - Real.exp (-d) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    nlinarith [mul_le_of_le_one_left hd_nn hu1, Real.add_one_le_exp (-d), Real.exp_pos (-u₂)]
  rw [abs_sub_comm, abs_of_nonneg hge, abs_sub_comm, abs_of_nonneg hd]; exact hle

private theorem abs_hProf_sub_le {u₁ u₂ : ℝ} (h1 : 0 ≤ u₁) (h2 : 0 ≤ u₂) :
    |hProf u₁ - hProf u₂| ≤ 2 * |u₁ - u₂| := by
  wlog h12 : u₁ ≤ u₂ generalizing u₁ u₂
  · rw [abs_sub_comm, abs_sub_comm u₁ u₂]; exact this h2 h1 (le_of_not_ge h12)
  set d := u₂ - u₁; have hd : 0 ≤ d := sub_nonneg.mpr h12
  have he2 : Real.exp (-u₂) = Real.exp (-u₁) * Real.exp (-d) := by
    rw [← Real.exp_add]; congr 1; ring
  have heq : hProf u₂ - hProf u₁ =
      d * (1 - Real.exp (-u₂)) + u₁ * Real.exp (-u₁) * (1 - Real.exp (-d)) := by
    dsimp [hProf]; rw [he2]; dsimp [d]; ring
  have hu2_nn : 0 ≤ 1 - Real.exp (-u₂) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hd_nn : 0 ≤ 1 - Real.exp (-d) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hu1 : u₁ * Real.exp (-u₁) ≤ 1 := by
    have hpr : Real.exp u₁ * Real.exp (-u₁) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.add_one_le_exp u₁, Real.exp_pos (-u₁)]
  have hge : 0 ≤ hProf u₂ - hProf u₁ := by
    rw [heq]; exact add_nonneg (mul_nonneg hd hu2_nn)
      (mul_nonneg (mul_nonneg h1 (Real.exp_pos _).le) hd_nn)
  have hle : hProf u₂ - hProf u₁ ≤ 2 * d := by
    rw [heq]
    linarith [mul_le_of_le_one_right hd (by linarith [Real.exp_pos (-u₂)] : 1 - Real.exp (-u₂) ≤ 1),
      (mul_le_of_le_one_left hd_nn hu1).trans
        (show 1 - Real.exp (-d) ≤ d by linarith [Real.add_one_le_exp (-d)])]
  rw [abs_sub_comm, abs_of_nonneg hge, abs_sub_comm, abs_of_nonneg hd]; exact hle

private theorem abs_vFn_sub_le {k : ℕ} {α₁ q₁ q₂ c : ℝ} (hα₁_pos : 0 < α₁) (hα₁_lt1 : α₁ < 1)
    (h1 : 0 ≤ q₁) (h2 : 0 ≤ q₂) (hd : |q₁ - q₂| ≤ c) :
    |vProf ((k : ℝ) * α₁ * q₁) - vProf ((k : ℝ) * α₁ * q₂)| ≤ (k : ℝ) * c := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  refine (abs_vProf_sub_le (by positivity) (by positivity)).trans ?_
  rw [show (k : ℝ) * α₁ * q₁ - (k : ℝ) * α₁ * q₂ = (k : ℝ) * α₁ * (q₁ - q₂) by ring,
    abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (mul_le_of_le_one_right hk_nn hα₁_lt1.le) hd (abs_nonneg _) hk_nn

private theorem abs_hFn_sub_le {k : ℕ} {α₁ q₁ q₂ c : ℝ} (hα₁_pos : 0 < α₁) (hα₁_lt1 : α₁ < 1)
    (h1 : 0 ≤ q₁) (h2 : 0 ≤ q₂) (hd : |q₁ - q₂| ≤ c) :
    |hProf ((k : ℝ) * α₁ * q₁) - hProf ((k : ℝ) * α₁ * q₂)| ≤ 2 * (k : ℝ) * c := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  refine (abs_hProf_sub_le (by positivity) (by positivity)).trans ?_
  rw [show (k : ℝ) * α₁ * q₁ - (k : ℝ) * α₁ * q₂ = (k : ℝ) * α₁ * (q₁ - q₂) by ring,
    abs_mul, abs_of_nonneg (by positivity), mul_assoc 2 (k : ℝ) c]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_of_le_one_right hk_nn hα₁_lt1.le) hd (abs_nonneg _) hk_nn) zero_le_two

private theorem exists_anti_bracket (f : ℕ → ℕ) :
    ∀ R : ℕ, 1 ≤ R → ∀ t : ℕ, f R ≤ t → t ≤ f 0 → ∃ s < R, f (s + 1) ≤ t ∧ t ≤ f s := by
  intro R; induction R with
  | zero => intro h; omega
  | succ R ih =>
    intro _ t hlo hhi
    rcases eq_or_lt_of_le (Nat.zero_le R) with rfl | hRpos
    · exact ⟨0, by omega, hlo, hhi⟩
    · by_cases hR : f R ≤ t
      · obtain ⟨s, hs, h1, h2⟩ := ih hRpos t hR hhi; exact ⟨s, by omega, h1, h2⟩
      · exact ⟨R, by omega, hlo, by omega⟩

private theorem suffixHeavyVerts_anti {N n : ℕ} (x : Fin N → Fin n) (π : Equiv.Perm (Fin N))
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : suffixHeavyVerts x π t₂ ≤ suffixHeavyVerts x π t₁ := by
  rw [suffixHeavyVerts_def, suffixHeavyVerts_def]
  refine Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    le_trans (Finset.mem_filter.mp hv).2 (by
      rw [aliveDeg_def, aliveDeg_def]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (suffixSet_anti π h)))⟩

private theorem suffixHeavyHalfEdges_anti {N n : ℕ} (x : Fin N → Fin n) (π : Equiv.Perm (Fin N))
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : suffixHeavyHalfEdges x π t₂ ≤ suffixHeavyHalfEdges x π t₁ := by
  rw [suffixHeavyHalfEdges_def, suffixHeavyHalfEdges_def]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hdeg : aliveDeg x (suffixSet π t₂) v ≤ aliveDeg x (suffixSet π t₁) v := by
    rw [aliveDeg_def, aliveDeg_def]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (suffixSet_anti π h))
  split_ifs <;> omega

private theorem peel_martingale_prod_chebyshev_le {m n k : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    (hN : 2 * (k : ℝ) ≤ ε * ((k * m : ℕ) : ℝ))
    {j : ℕ} (hj : k * j ≤ k * m) (hrem : ε * ((k * m : ℕ) : ℝ) ≤ ((k * m - k * j : ℕ) : ℝ)) :
    ((Finset.univ.filter fun p : (Fin (k * m) → Fin n) × Equiv.Perm (Fin (k * m)) ↦
      η * ((k * m : ℕ) : ℝ) ≤
        |peelStoppedMartingale p.1 p.2 j - ((k * m + 1 : ℕ) : ℝ)|).card : ℝ) /
      ((n : ℝ) ^ (k * m) * ((k * m).factorial : ℝ)) ≤
      (4 * (k : ℝ) / (ε ^ 4 * η ^ 2)) / ((k * m : ℕ) : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < ((k * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsum_card : ((Finset.univ.filter fun p : (Fin (k * m) → Fin n) × Equiv.Perm (Fin (k * m)) ↦
      η * ((k * m : ℕ) : ℝ) ≤
        |peelStoppedMartingale p.1 p.2 j - ((k * m + 1 : ℕ) : ℝ)|).card : ℝ) =
      ∑ x : Fin (k * m) → Fin n, ((Finset.univ.filter fun π : Equiv.Perm (Fin (k * m)) ↦
        η * ((k * m : ℕ) : ℝ) ≤
          |peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)|).card : ℝ) := by
    rw [← Nat.cast_sum]; congr 1; rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
  rw [hsum_card, div_le_iff₀ (mul_pos (pow_pos hn_pos _) hfac_pos)]
  refine (Finset.sum_le_sum fun x _ ↦
    (div_le_iff₀ hfac_pos).mp (peel_martingale_chebyshev_le hk x hε hε1 hη hN hj hrem)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show (Fintype.card (Fin (k * m) → Fin n) : ℝ) = (n : ℝ) ^ (k * m) by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl]; ring

end GridHelpers

/-! ### 3. Deterministic grid sandwich for peeling -/

section DeterministicSandwich

private theorem suffix_grid_to_any {m n k R : ℕ} (hk : 3 ≤ k) (hR : 1 ≤ R)
    (hm_pos : 0 < m) (hn_pos : 0 < n) {α₁ δ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_lt1 : α₁ < 1)
    (hδ_pos : 0 < δ) (hR_inv : 1 / (R : ℝ) ≤ δ) (hN_inv : 1 / ((k * m : ℕ) : ℝ) ≤ δ)
    (hn_kn : 2 * ((k : ℝ) + 1) ≤ δ * (n : ℝ)) (hm_eq : m = Nat.floor (α₁ * (n : ℝ)))
    {x : Fin (k * m) → Fin n} {π : Equiv.Perm (Fin (k * m))}
    (hsuff : ∀ s ∈ Finset.range (R + 1),
      let ts := Nat.floor ((1 - (s : ℝ) / (R : ℝ)) * ((k * m : ℕ) : ℝ))
      let μ := ((k * m - ts : ℕ) : ℝ) / (n : ℝ)
      |(suffixHeavyVerts x π ts : ℝ) - (n : ℝ) * vProf μ| < δ * (n : ℝ) ∧
      |(suffixHeavyHalfEdges x π ts : ℝ) - (n : ℝ) * hProf μ| < δ * (n : ℝ))
    {t : ℕ} (ht : t ≤ k * m) :
    let q := ((k * m - t : ℕ) : ℝ) / ((k * m : ℕ) : ℝ)
    |(suffixHeavyVerts x π t : ℝ) - (n : ℝ) * vProf ((k : ℝ) * α₁ * q)| ≤
      (2 + 2 * (k : ℝ)) * δ * (n : ℝ) ∧
    |(suffixHeavyHalfEdges x π t : ℝ) - (n : ℝ) * hProf ((k : ℝ) * α₁ * q)| ≤
      (2 + 4 * (k : ℝ)) * δ * (n : ℝ) := by
  intro q
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hN_rpos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hm_pos)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le : (m : ℝ) ≤ α₁ * (n : ℝ) := by rw [hm_eq]; exact Nat.floor_le (by positivity)
  have hm_gt : α₁ * (n : ℝ) - 1 < (m : ℝ) := by
    rw [hm_eq]; linarith [Nat.lt_floor_add_one (α₁ * (n : ℝ))]
  have hN_le : ((k * m : ℕ) : ℝ) ≤ (k : ℝ) * α₁ * (n : ℝ) := by push_cast; nlinarith
  have hN_gt : (k : ℝ) * α₁ * (n : ℝ) - (k : ℝ) < ((k * m : ℕ) : ℝ) := by push_cast; nlinarith
  let tGrid : ℕ → ℕ := fun s ↦ Nat.floor ((1 - (s : ℝ) / (R : ℝ)) * ((k * m : ℕ) : ℝ))
  have hsuff_grid : ∀ s ∈ Finset.range (R + 1),
      |(suffixHeavyVerts x π (tGrid s) : ℝ) -
        (n : ℝ) * vProf ((k : ℝ) * α₁ * ((s : ℝ) / (R : ℝ)))| ≤
        2 * δ * (n : ℝ) ∧
      |(suffixHeavyHalfEdges x π (tGrid s) : ℝ) -
        (n : ℝ) * hProf ((k : ℝ) * α₁ * ((s : ℝ) / (R : ℝ)))| ≤ 2 * δ * (n : ℝ) := by
    intro s hs; set qs := (s : ℝ) / (R : ℝ)
    have hqs0 : 0 ≤ qs := by positivity
    have hqs1 : qs ≤ 1 :=
      (div_le_one hR_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
    have ht_le_N : tGrid s ≤ k * m := Nat.floor_le_of_le (by nlinarith)
    have ht_le : (tGrid s : ℝ) ≤ (1 - qs) * ((k * m : ℕ) : ℝ) := Nat.floor_le (by nlinarith)
    have ht_gt : (1 - qs) * ((k * m : ℕ) : ℝ) - 1 < (tGrid s : ℝ) := by
      dsimp [tGrid]; linarith [Nat.lt_floor_add_one ((1 - qs) * ((k * m : ℕ) : ℝ))]
    set μs := ((k * m - tGrid s : ℕ) : ℝ) / (n : ℝ)
    have hμ_diff : |μs - (k : ℝ) * α₁ * qs| ≤ ((k : ℝ) + 1) / (n : ℝ) := by
      have h3 : |((k * m - tGrid s : ℕ) : ℝ) - (k : ℝ) * α₁ * (n : ℝ) * qs| ≤ (k : ℝ) + 1 := by
        rw [Nat.cast_sub ht_le_N, abs_le]; constructor <;> nlinarith
      rw [show μs - (k : ℝ) * α₁ * qs =
          (((k * m - tGrid s : ℕ) : ℝ) - (k : ℝ) * α₁ * (n : ℝ) * qs) / (n : ℝ) by
        dsimp [μs]; field_simp [hn_rpos.ne'], abs_div, abs_of_pos hn_rpos]
      exact div_le_div_of_nonneg_right h3 hn_rpos.le
    obtain ⟨hVs, hHs⟩ := hsuff s hs
    have hV_err : |(n : ℝ) * vProf μs - (n : ℝ) * vProf ((k : ℝ) * α₁ * qs)| ≤ δ * (n : ℝ) :=
      (abs_mul_sub_mul_le hn_rpos.le ((abs_vProf_sub_le (by positivity) (by positivity)).trans
        hμ_diff)).trans (by rw [mul_div_cancel₀ _ hn_rpos.ne']; linarith)
    have hH_err : |(n : ℝ) * hProf μs - (n : ℝ) * hProf ((k : ℝ) * α₁ * qs)| ≤ δ * (n : ℝ) :=
      (abs_mul_sub_mul_le hn_rpos.le ((abs_hProf_sub_le (by positivity) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hμ_diff zero_le_two))).trans
        ((show (n : ℝ) * (2 * (((k : ℝ) + 1) / (n : ℝ))) = 2 * ((k : ℝ) + 1) by
          field_simp [hn_rpos.ne']).le.trans hn_kn)
    rw [abs_le] at hV_err hH_err; rw [abs_lt] at hVs hHs
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have ht0 : tGrid 0 = k * m := by
    dsimp [tGrid]; rw [Nat.cast_zero, zero_div, sub_zero, one_mul, Nat.floor_natCast]
  have htR : tGrid R = 0 := by dsimp [tGrid]; rw [div_self hR_pos.ne', sub_self, zero_mul]; simp
  obtain ⟨s, hsR, ht_lo, ht_hi⟩ := exists_anti_bracket tGrid R hR t (by omega) (by omega)
  set qs := (s : ℝ) / (R : ℝ); set qs1 := ((s + 1 : ℕ) : ℝ) / (R : ℝ)
  have hqs_le_q : qs ≤ q := by
    have ht_le : (tGrid s : ℝ) ≤ (1 - qs) * ((k * m : ℕ) : ℝ) := Nat.floor_le (by
      have : qs ≤ 1 := (div_le_one hR_pos).mpr (by exact_mod_cast (show s ≤ R by omega)); nlinarith)
    have ht_t : (t : ℝ) ≤ (tGrid s : ℝ) := by exact_mod_cast ht_hi
    dsimp [q]; rw [le_div_iff₀ hN_rpos, Nat.cast_sub ht]; nlinarith
  have hq_le_qs1 : q ≤ qs1 + 1 / ((k * m : ℕ) : ℝ) := by
    have ht_gt : (1 - qs1) * ((k * m : ℕ) : ℝ) - 1 < (tGrid (s + 1) : ℝ) := by
      dsimp [tGrid]; linarith [Nat.lt_floor_add_one ((1 - qs1) * ((k * m : ℕ) : ℝ))]
    have ht_t : (tGrid (s + 1) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_lo
    dsimp [q]; rw [div_le_iff₀ hN_rpos, Nat.cast_sub ht]
    have : (qs1 + 1 / ((k * m : ℕ) : ℝ)) * ((k * m : ℕ) : ℝ) = qs1 * ((k * m : ℕ) : ℝ) + 1 := by
      field_simp [hN_rpos.ne']
    linarith
  have hstep_q : qs1 - qs = 1 / (R : ℝ) := by dsimp [qs, qs1]; rw [Nat.cast_succ, add_div]; ring
  have hds : |qs - q| ≤ 2 * δ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hds1 : |qs1 - q| ≤ 2 * δ := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hVs, hHs⟩ := hsuff_grid s (Finset.mem_range.mpr (by omega))
  obtain ⟨hVs1, hHs1⟩ := hsuff_grid (s + 1) (Finset.mem_range.mpr (by omega))
  have hV1 : (suffixHeavyVerts x π (tGrid s) : ℝ) ≤ _ :=
    Nat.cast_le.mpr (suffixHeavyVerts_anti x π ht_hi)
  have hV2 : _ ≤ (suffixHeavyVerts x π (tGrid (s + 1)) : ℝ) :=
    Nat.cast_le.mpr (suffixHeavyVerts_anti x π ht_lo)
  have hH1 : (suffixHeavyHalfEdges x π (tGrid s) : ℝ) ≤ _ :=
    Nat.cast_le.mpr (suffixHeavyHalfEdges_anti x π ht_hi)
  have hH2 : _ ≤ (suffixHeavyHalfEdges x π (tGrid (s + 1)) : ℝ) :=
    Nat.cast_le.mpr (suffixHeavyHalfEdges_anti x π ht_lo)
  have hvs := abs_mul_sub_mul_le hn_rpos.le (abs_vFn_sub_le (k :=
    k) hα₁_pos hα₁_lt1 (by positivity) (by positivity) hds)
  have hvs1 := abs_mul_sub_mul_le hn_rpos.le (abs_vFn_sub_le (k :=
    k) hα₁_pos hα₁_lt1 (by positivity) (by positivity) hds1)
  have hhs := abs_mul_sub_mul_le hn_rpos.le (abs_hFn_sub_le (k :=
    k) hα₁_pos hα₁_lt1 (by positivity) (by positivity) hds)
  have hhs1 := abs_mul_sub_mul_le hn_rpos.le (abs_hFn_sub_le (k :=
    k) hα₁_pos hα₁_lt1 (by positivity) (by positivity) hds1)
  rw [abs_le] at hVs hVs1 hHs hHs1 hvs hvs1 hhs hhs1
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem mart_to_norm_q {m n k j : ℕ} (hk : 3 ≤ k) (hm_pos : 0 < m)
    {δ : ℝ} (hN_inv : 1 / ((k * m : ℕ) : ℝ) ≤ δ)
    {x : Fin (k * m) → Fin n} {π : Equiv.Perm (Fin (k * m))}
    (hmart : |peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)| < δ * ((k * m : ℕ) : ℝ)) :
    let j' := min j (peelStopTime x π)
    |((k * m - peelPtr x π j' : ℕ) : ℝ) / ((k * m : ℕ) : ℝ) - peelNorm (k * m) k j'| ≤ 2 * δ := by
  intro j'
  have hN_rpos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hm_pos)
  have hpn_pos : 0 < peelNorm (k * m) k j' :=
    peelNorm_pos (by omega)
      (Nat.mul_le_mul_left k (le_trans (Nat.min_le_right _ _) (peelStopTime_le x π)))
  have hpn_le1 : peelNorm (k * m) k j' ≤ 1 := peelNorm_le_one (k * m) k j'
  rw [peelStoppedMartingale_def] at hmart
  have hmul_abs : |((k * m - peelPtr x π j' + 1 : ℕ) : ℝ) -
      ((k * m + 1 : ℕ) : ℝ) * peelNorm (k * m) k j'| < δ * ((k * m : ℕ) : ℝ) := by
    rw [show ((k * m - peelPtr x π j' + 1 : ℕ) : ℝ) - ((k * m +
      1 : ℕ) : ℝ) * peelNorm (k * m) k j' =
        (((k * m - peelPtr x π j' + 1 : ℕ) : ℝ) / peelNorm (k * m) k j' -
          ((k * m + 1 : ℕ) : ℝ)) * peelNorm (k * m) k j' by field_simp [hpn_pos.ne'],
      abs_mul, abs_of_pos hpn_pos]
    exact (mul_le_of_le_one_right (abs_nonneg _) hpn_le1).trans_lt hmart
  have hdiff_le : |((k * m - peelPtr x π j' : ℕ) : ℝ) -
      ((k * m : ℕ) : ℝ) * peelNorm (k * m) k j'| ≤ δ * ((k * m : ℕ) : ℝ) + 1 := by
    rw [abs_lt] at hmul_abs; push_cast at hmul_abs ⊢; exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show ((k * m - peelPtr x π j' : ℕ) : ℝ) / ((k * m : ℕ) : ℝ) - peelNorm (k * m) k j' =
      (((k * m - peelPtr x π j' : ℕ) : ℝ) - ((k * m : ℕ) : ℝ) * peelNorm (k * m) k j') /
        ((k * m : ℕ) : ℝ) by field_simp [hN_rpos.ne'], abs_div, abs_of_pos hN_rpos]
  exact (div_le_div_of_nonneg_right hdiff_le hN_rpos.le).trans
    (by rw [show (δ * ((k * m : ℕ) : ℝ) + 1) / ((k * m : ℕ) : ℝ) =
      δ + 1 / ((k * m : ℕ) : ℝ) by field_simp [hN_rpos.ne']]; linarith)

private theorem peelNorm_jGrid_approx {m k : ℕ} (hk : 3 ≤ k) (hm_pos : 0 < m)
    {ε_rem q δ : ℝ} (hε_pos : 0 < ε_rem) (hε_le1 : ε_rem ≤ 1)
    (hq_pos : 0 < q) (hq_le1 : q ≤ 1) (hpow_ge : ε_rem ≤ q ^ ((k : ℝ) / ((k : ℝ) - 1)))
    (hN_2k : 2 * (k : ℝ) ≤ ε_rem * ((k * m : ℕ) : ℝ))
    (herr : 1 / (ε_rem * (m : ℝ)) + (k : ℝ) / (ε_rem ^ 2 * ((k * m : ℕ) : ℝ)) ≤ δ) :
    let j := Nat.floor ((m : ℝ) * (1 - q ^ ((k : ℝ) / ((k : ℝ) - 1))))
    k * j ≤ k * m ∧ ε_rem * ((k * m : ℕ) : ℝ) ≤ ((k * m - k * j : ℕ) : ℝ) ∧
    |peelNorm (k * m) k j - q| ≤ δ := by
  intro j
  set p := (k : ℝ) / ((k : ℝ) - 1); set p_inv := ((k : ℝ) - 1) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp_pos : 0 < p := div_pos hk_pos (by linarith)
  have hp_inv_pos : 0 < p_inv := div_pos (by linarith) hk_pos
  have hp_inv_le1 : p_inv ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
  have hpp_inv : p * p_inv = 1 := by
    dsimp [p, p_inv]; field_simp [hk_pos.ne', (show (k : ℝ) - 1 ≠ 0 by linarith)]
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hN_rpos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hm_pos)
  have hpow_pos : 0 < q ^ p := Real.rpow_pos_of_pos hq_pos p
  have hpow_le1 : q ^ p ≤ 1 := Real.rpow_le_one hq_pos.le hq_le1 hp_pos.le
  have hj_le : (j : ℝ) ≤ (m : ℝ) * (1 - q ^ p) := Nat.floor_le (by nlinarith)
  have hj_gt : (m : ℝ) * (1 - q ^ p) - 1 < (j : ℝ) := by
    dsimp [j]; linarith [Nat.lt_floor_add_one ((m : ℝ) * (1 - q ^ p))]
  have hkj_le : k * j ≤ k * m := Nat.mul_le_mul_left k (Nat.floor_le_of_le (by nlinarith))
  have hrem_pow : q ^ p * ((k * m : ℕ) : ℝ) ≤ ((k * m - k * j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkj_le, Nat.cast_mul, Nat.cast_mul]; nlinarith
  have hrem_ge : ε_rem * ((k * m : ℕ) : ℝ) ≤ ((k * m - k * j : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_right hpow_ge hN_rpos.le).trans hrem_pow
  have hrem_ub : ((k * m - k * j : ℕ) : ℝ) / ((k * m : ℕ) : ℝ) ≤ q ^ p + 1 / (m : ℝ) := by
    rw [div_le_iff₀ hN_rpos, Nat.cast_sub hkj_le, Nat.cast_mul, Nat.cast_mul]
    have : (q ^ p + 1 / (m : ℝ)) * ((k : ℝ) * (m : ℝ)) = q ^ p * ((k : ℝ) * (m : ℝ)) + (k : ℝ) := by
      field_simp [hm_rpos.ne']
    nlinarith
  have hx_rpow : (q ^ p) ^ p_inv = q := by rw [← Real.rpow_mul hq_pos.le, hpp_inv, Real.rpow_one]
  have hrpow_lb : q ≤ (((k * m - k * j : ℕ) : ℝ) / ((k * m : ℕ) : ℝ)) ^ p_inv := by
    rw [← hx_rpow]
    exact Real.rpow_le_rpow hpow_pos.le ((le_div_iff₀ hN_rpos).mpr hrem_pow) hp_inv_pos.le
  have hrpow_ub : (((k * m - k * j : ℕ) : ℝ) / ((k * m : ℕ) : ℝ)) ^ p_inv ≤
      q + 1 / (ε_rem * (m : ℝ)) := by
    set x := q ^ p
    have h1u : (1 + (1 / (m : ℝ)) / x) ^ p_inv ≤ 1 + (1 / (m : ℝ)) / x :=
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity))
        hp_inv_le1).trans_eq (Real.rpow_one _)
    have hmul : q * ((1 / (m : ℝ)) / x) ≤ 1 / (ε_rem * (m : ℝ)) :=
      (mul_le_mul hq_le1 (div_le_div_of_nonneg_left (by positivity : 0 ≤
        1 / (m : ℝ)) hε_pos hpow_ge)
        (by positivity) zero_le_one).trans_eq (by ring)
    have hsplit : (x + 1 / (m : ℝ)) ^ p_inv = q * (1 + (1 / (m : ℝ)) / x) ^ p_inv := by
      rw [show x + 1 / (m : ℝ) = x * (1 + (1 / (m : ℝ)) / x) by field_simp [hpow_pos.ne'],
        Real.mul_rpow hpow_pos.le (by positivity), hx_rpow]
    have hstep := (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hN_rpos.le) hrem_ub
      hp_inv_pos.le).trans_eq hsplit
    nlinarith [mul_le_mul_of_nonneg_left h1u hq_pos.le]
  have hnorm := abs_peelNorm_sub_rpow_le hk hε_pos hε_le1 hN_2k hkj_le hrem_ge
  rw [abs_le] at hnorm
  exact ⟨hkj_le, hrem_ge, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem peel_stop_lt_jGrid_zero {m n k : ℕ} (hk : 3 ≤ k) (hn_pos : 0 < n)
    {α₁ q_lo cNeg δ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_lt1 : α₁ < 1)
    (hm_le : (m : ℝ) ≤ α₁ * (n : ℝ)) (hq_lo : 0 < q_lo) (hδ_cNeg : (3 + 10 * (k : ℝ)) * δ < cNeg)
    (hk_n_le : (k : ℝ) / (n : ℝ) ≤ δ)
    (hdrift_neg : (k : ℝ) * α₁ * q_lo ^ ((k : ℝ) / ((k : ℝ) - 1)) - hProf ((k : ℝ) * α₁ * q_lo) ≤
      -cNeg)
    {x : Fin (k * m) → Fin n} {π : Equiv.Perm (Fin (k * m))}
    (hH_any : ∀ t ≤ k * m,
      |(suffixHeavyHalfEdges x π t : ℝ) -
        (n : ℝ) * hProf ((k : ℝ) * α₁ * (((k * m - t : ℕ) : ℝ) / ((k * m : ℕ) : ℝ)))| ≤
        (2 + 4 * (k : ℝ)) * δ * (n : ℝ))
    (hnorm0 : |peelNorm (k * m) k (Nat.floor ((m : ℝ) * (1 - q_lo ^ ((k : ℝ) / ((k : ℝ) - 1))))) -
      q_lo| ≤ δ)
    (hmart0 :
      let j' := min (Nat.floor ((m : ℝ) * (1 - q_lo ^ ((k : ℝ) / ((k : ℝ) -
        1))))) (peelStopTime x π)
      |((k * m - peelPtr x π j' : ℕ) : ℝ) / ((k * m : ℕ) : ℝ) - peelNorm (k * m) k j'| ≤ 2 * δ) :
    peelStopTime x π < Nat.floor ((m : ℝ) * (1 - q_lo ^ ((k : ℝ) / ((k : ℝ) - 1)))) := by
  set p := (k : ℝ) / ((k : ℝ) - 1); set j₀ := Nat.floor ((m : ℝ) * (1 - q_lo ^ p))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hp_pos : 0 < p := div_pos hk_pos (by linarith)
  by_contra hge; push Not at hge
  have hmq := hmart0; dsimp only at hmq; rw [Nat.min_eq_left hge] at hmq
  set t₀ := peelPtr x π j₀; set q₀ := ((k * m - t₀ : ℕ) : ℝ) / ((k * m : ℕ) : ℝ)
  have hq₀_diff : |q₀ - q_lo| ≤ 3 * δ := by
    rw [abs_le] at hmq hnorm0 ⊢; exact ⟨by linarith, by linarith⟩
  have hH_t₀ := hH_any t₀ (peelPtr_le x π j₀)
  have hH_lip := abs_mul_sub_mul_le hn_rpos.le
    (abs_hFn_sub_le (k := k) hα₁_pos hα₁_lt1 (by positivity) hq_lo.le hq₀_diff)
  have hj₀_gt : (m : ℝ) * (1 - q_lo ^ p) - 1 < (j₀ : ℝ) := by
    dsimp [j₀]; linarith [Nat.lt_floor_add_one ((m : ℝ) * (1 - q_lo ^ p))]
  have hrem_ub : ((k * m - k * j₀ : ℕ) : ℝ) ≤ (n : ℝ) * ((k : ℝ) * α₁ * q_lo ^ p) + (k : ℝ) := by
    have hj₀_le_m : j₀ ≤ m := Nat.floor_le_of_le (by
      have := Real.rpow_pos_of_pos hq_lo p; nlinarith)
    rw [Nat.cast_sub (Nat.mul_le_mul_left k hj₀_le_m), Nat.cast_mul, Nat.cast_mul]
    have hkm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le hk_pos.le)
      (Real.rpow_nonneg hq_lo.le p)
    linarith [mul_le_mul_of_nonneg_left hj₀_gt.le hk_pos.le]
  have hpeel_le : (suffixHeavyHalfEdges x π t₀ : ℝ) ≤ ((k * m - k * j₀ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (suffixHeavyHalfEdges_peelPtr_le (by omega) x π hge)
  rw [abs_le] at hH_t₀ hH_lip
  have h1 : (n : ℝ) * (hProf ((k : ℝ) * α₁ * q_lo) - (k : ℝ) * α₁ * q_lo ^ p) ≤
      ((2 + 10 * (k : ℝ)) * δ + (k : ℝ) / (n : ℝ)) * (n : ℝ) := by
    rw [show ((2 + 10 * (k : ℝ)) * δ + (k : ℝ) / (n : ℝ)) * (n : ℝ) =
      (2 + 10 * (k : ℝ)) * δ * (n : ℝ) + (k : ℝ) by field_simp [hn_rpos.ne']]; linarith
  linarith [le_of_mul_le_mul_left (h1.trans_eq (mul_comm _ _)) hn_rpos]

private theorem peel_grid_r_lt_hi {m n k : ℕ} (hk : 3 ≤ k) (hn_pos : 0 < n)
    {α₁ qR q_hi cPos δ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_lt1 : α₁ < 1)
    (hm_gt : α₁ * (n : ℝ) - 1 < (m : ℝ)) (hqR_pos : 0 < qR) (hqR_le1 : qR ≤ 1)
    (hδ_cPos : (3 + 12 * (k : ℝ)) * δ < cPos) (hk_n_le : (k : ℝ) / (n : ℝ) ≤ δ)
    (hdrift_pos : ∀ q ∈ Icc q_hi 1,
      cPos ≤ (k : ℝ) * α₁ * q ^ ((k : ℝ) / ((k : ℝ) - 1)) - hProf ((k : ℝ) * α₁ * q))
    {x : Fin (k * m) → Fin n} {π : Equiv.Perm (Fin (k * m))}
    (hj_hi : peelStopTime x π ≤ Nat.floor ((m : ℝ) * (1 - qR ^ ((k : ℝ) / ((k : ℝ) - 1)))))
    (hqS_diff : |((k * m - peelPtr x π (peelStopTime x π) : ℕ) : ℝ) / ((k * m : ℕ) : ℝ) - qR| ≤
      4 * δ)
    (hH_stop : |(suffixHeavyHalfEdges x π (peelPtr x π (peelStopTime x π)) : ℝ) -
      (n : ℝ) * hProf ((k : ℝ) * α₁ *
        (((k * m - peelPtr x π (peelStopTime x π) : ℕ) : ℝ) / ((k * m : ℕ) : ℝ)))| ≤
      (2 + 4 * (k : ℝ)) * δ * (n : ℝ)) :
    qR < q_hi := by
  set p := (k : ℝ) / ((k : ℝ) - 1); set jR := Nat.floor ((m : ℝ) * (1 - qR ^ p))
  set tS := peelPtr x π (peelStopTime x π)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hp_pos : 0 < p := div_pos hk_pos (by linarith)
  by_contra hge; push Not at hge
  have hH_lip := abs_mul_sub_mul_le hn_rpos.le
    (abs_hFn_sub_le (k := k) hα₁_pos hα₁_lt1 (by positivity) hqR_pos.le hqS_diff)
  have hpow_pos : 0 < qR ^ p := Real.rpow_pos_of_pos hqR_pos p
  have hpow_le1 : qR ^ p ≤ 1 := Real.rpow_le_one hqR_pos.le hqR_le1 hp_pos.le
  have hrem_lb : (n : ℝ) * ((k : ℝ) * α₁ * qR ^ p) - (k : ℝ) ≤
      ((k * m - k * peelStopTime x π : ℕ) : ℝ) := by
    have hcast_le : ((k * m - k * jR : ℕ) : ℝ) ≤ ((k * m - k * peelStopTime x π : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le_sub_left (Nat.mul_le_mul_left k hj_hi) (k * m))
    rw [Nat.cast_sub (Nat.mul_le_mul_left k (Nat.floor_le_of_le (by nlinarith))),
      Nat.cast_mul, Nat.cast_mul] at hcast_le
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_gt.le hk_pos.le) hpow_pos.le
    have h2 : (k : ℝ) * qR ^ p ≤ (k : ℝ) := mul_le_of_le_one_right hk_pos.le hpow_le1
    linarith [mul_le_mul_of_nonneg_left (Nat.floor_le (by nlinarith) : (jR : ℝ) ≤ _) hk_pos.le]
  have hstop_eq : (suffixHeavyHalfEdges x π tS : ℝ) = ((k * m - k * peelStopTime x π : ℕ) : ℝ) :=
    Nat.cast_inj.mpr (suffixHeavyHalfEdges_peelPtr_stop (by omega) x π)
  have hdrift_r := hdrift_pos qR ⟨hge, hqR_le1⟩
  rw [abs_le] at hH_stop hH_lip
  have h1 : (n : ℝ) * ((k : ℝ) * α₁ * qR ^ p - hProf ((k : ℝ) * α₁ * qR)) ≤
      ((2 + 12 * (k : ℝ)) * δ + (k : ℝ) / (n : ℝ)) * (n : ℝ) := by
    rw [show ((2 + 12 * (k : ℝ)) * δ + (k : ℝ) / (n : ℝ)) * (n : ℝ) =
      (2 + 12 * (k : ℝ)) * δ * (n : ℝ) + (k : ℝ) by field_simp [hn_rpos.ne']]; linarith
  linarith [le_of_mul_le_mul_left (h1.trans_eq (mul_comm _ _)) hn_rpos]

private theorem peel_typical_of_band {m n k : ℕ} (hk : 3 ≤ k) (hn_pos : 0 < n)
    {α₁ qR c₀ βMin ε₀ δ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_lt1 : α₁ < 1) (hqR_pos : 0 < qR)
    (hβMin_pos : 0 < βMin) (hε₀_pos : 0 < ε₀) (hβ_lt : βMin < 1 - ε₀)
    (hδ_pos : 0 < δ) (hδ_c₀ : (2 + 12 * (k : ℝ)) * δ ≤ c₀)
    (hδ_εc : (2 + 12 * (k : ℝ)) * δ ≤ ε₀ * c₀)
    (hband : 2 * c₀ ≤ vProf ((k : ℝ) * α₁ * qR) ∧
      (βMin + ε₀) * vProf ((k : ℝ) * α₁ * qR) ≤ hProf ((k : ℝ) * α₁ * qR) / (k : ℝ) ∧
      hProf ((k : ℝ) * α₁ * qR) / (k : ℝ) ≤ (1 - 2 * ε₀) * vProf ((k : ℝ) * α₁ * qR))
    {x : Fin (k * m) → Fin n} {π : Equiv.Perm (Fin (k * m))}
    (hqS_diff : |((k * m - peelPtr x π (peelStopTime x π) : ℕ) : ℝ) / ((k * m : ℕ) : ℝ) - qR| ≤
      4 * δ)
    (hVH_stop :
      let qS := ((k * m - peelPtr x π (peelStopTime x π) : ℕ) : ℝ) / ((k * m : ℕ) : ℝ)
      |(suffixHeavyVerts x π (peelPtr x π (peelStopTime x π)) : ℝ) -
        (n : ℝ) * vProf ((k : ℝ) * α₁ * qS)| ≤ (2 + 2 * (k : ℝ)) * δ * (n : ℝ) ∧
      |(suffixHeavyHalfEdges x π (peelPtr x π (peelStopTime x π)) : ℝ) -
        (n : ℝ) * hProf ((k : ℝ) * α₁ * qS)| ≤ (2 + 4 * (k : ℝ)) * δ * (n : ℝ)) :
    c₀ * (n : ℝ) ≤ (peelStopHeavyVerts x π : ℝ) ∧
      βMin * (peelStopHeavyVerts x π : ℝ) ≤ ((m - peelStopTime x π : ℕ) : ℝ) ∧
      ((m - peelStopTime x π : ℕ) : ℝ) ≤ (1 - ε₀) * (peelStopHeavyVerts x π : ℝ) := by
  set tS := peelPtr x π (peelStopTime x π)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  obtain ⟨hv_lb, he_lb, he_ub⟩ := hband; obtain ⟨hV_tS, hH_tS⟩ := hVH_stop
  set vR := vProf ((k : ℝ) * α₁ * qR); set eR := hProf ((k : ℝ) * α₁ * qR) / (k : ℝ)
  have hV_lip := abs_mul_sub_mul_le hn_rpos.le
    (abs_vFn_sub_le (k := k) hα₁_pos hα₁_lt1 (by positivity) hqR_pos.le hqS_diff)
  have hH_lip := abs_mul_sub_mul_le hn_rpos.le
    (abs_hFn_sub_le (k := k) hα₁_pos hα₁_lt1 (by positivity) hqR_pos.le hqS_diff)
  set M_err := (2 + 12 * (k : ℝ)) * δ; have hM_nn : 0 ≤ M_err := by positivity
  have hV_core : |(peelStopHeavyVerts x π : ℝ) - (n : ℝ) * vR| ≤ M_err * (n : ℝ) := by
    rw [peelStopHeavyVerts_def]; rw [abs_le] at hV_tS hV_lip ⊢
    have : 0 ≤ (k : ℝ) * δ * (n : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hE_eq : (k : ℝ) * ((m - peelStopTime x π : ℕ) : ℝ) = (suffixHeavyHalfEdges x π tS : ℝ) := by
    exact_mod_cast (show k * (m - peelStopTime x π) = suffixHeavyHalfEdges x π tS by
      rw [Nat.mul_sub_left_distrib, suffixHeavyHalfEdges_peelPtr_stop (by omega) x π])
  have hE_core : |((m - peelStopTime x π : ℕ) : ℝ) - (n : ℝ) * eR| ≤ M_err * (n : ℝ) := by
    have hH_core : |(suffixHeavyHalfEdges x π tS : ℝ) - (n : ℝ) * hProf ((k : ℝ) * α₁ * qR)| ≤
        M_err * (n : ℝ) := by rw [abs_le] at hH_tS hH_lip ⊢; exact ⟨by linarith, by linarith⟩
    have h1 : (k : ℝ) * |((m - peelStopTime x π : ℕ) : ℝ) - (n : ℝ) * eR| ≤ M_err * (n : ℝ) := by
      rw [← abs_of_pos hk_pos, ← abs_mul, mul_sub, hE_eq,
        show (k : ℝ) * ((n : ℝ) * eR) = (n : ℝ) * hProf ((k : ℝ) * α₁ * qR) by
          dsimp [eR]; field_simp [hk_pos.ne']]
      exact hH_core
    linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (k : ℝ))
      (abs_nonneg (((m - peelStopTime x π : ℕ) : ℝ) - (n : ℝ) * eR))]
  rw [abs_le] at hV_core hE_core
  have h1 := mul_le_mul_of_nonneg_left (show c₀ ≤ vR - M_err by linarith) hn_rpos.le
  have h2 := mul_le_mul_of_nonneg_left (show (1 + βMin) * M_err ≤ ε₀ * vR by nlinarith) hn_rpos.le
  have h3 := mul_le_mul_of_nonneg_left (show βMin * vR + ε₀ * vR ≤ eR by linarith) hn_rpos.le
  have h4 := mul_le_mul_of_nonneg_left (show (2 - ε₀) * M_err ≤ ε₀ * vR by nlinarith) hn_rpos.le
  have h5 := mul_le_mul_of_nonneg_left he_ub hn_rpos.le
  have hV_hi := mul_le_mul_of_nonneg_left (show (peelStopHeavyVerts x π : ℝ) ≤
    (n : ℝ) * vR + M_err * (n : ℝ) by linarith) hβMin_pos.le
  have hV_lo := mul_le_mul_of_nonneg_left (show (n : ℝ) * vR - M_err * (n : ℝ) ≤
    (peelStopHeavyVerts x π : ℝ) by linarith) (by linarith : 0 ≤ 1 - ε₀)
  exact ⟨by linarith, by linarith, by linarith⟩

end DeterministicSandwich

/-! ### 4. Multigraph 2-core identification and subcritical typicality theorem -/

section MainTheorem

private theorem peel_grid_good_typical {m n k R : ℕ} (hk : 3 ≤ k) (hR : 1 ≤ R)
    (hm_pos : 0 < m) (hn_pos : 0 < n) {α₁ q_lo q_hi cPos cNeg c₀ βMin ε₀ δ : ℝ}
    (hm_eq : m = Nat.floor (α₁ * (n : ℝ))) (hα₁_pos : 0 < α₁) (hα₁_lt1 : α₁ < 1)
    (hq_lo_pos : 0 < q_lo) (hq_lo_lt1 : q_lo < 1) (hβMin_pos : 0 < βMin) (hε₀_pos : 0 < ε₀)
    (hβ_lt : βMin < 1 - ε₀) (hδ_pos : 0 < δ) (hR_inv : 1 / (R : ℝ) ≤ δ)
    (hN_inv : 1 / ((k * m : ℕ) : ℝ) ≤ δ) (hn_kn : 2 * ((k : ℝ) + 1) ≤ δ * (n : ℝ))
    (hk_n_le : (k : ℝ) / (n : ℝ) ≤ δ) (hδ_cPos : (3 + 12 * (k : ℝ)) * δ < cPos)
    (hδ_cNeg : (3 + 10 * (k : ℝ)) * δ < cNeg) (hδ_c₀ : (2 + 12 * (k : ℝ)) * δ ≤ c₀)
    (hδ_εc : (2 + 12 * (k : ℝ)) * δ ≤ ε₀ * c₀)
    (hdrift_pos : ∀ q ∈ Icc q_hi 1,
      cPos ≤ (k : ℝ) * α₁ * q ^ ((k : ℝ) / ((k : ℝ) - 1)) - hProf ((k : ℝ) * α₁ * q))
    (hdrift_neg : (k : ℝ) * α₁ * q_lo ^ ((k : ℝ) / ((k : ℝ) - 1)) - hProf ((k : ℝ) * α₁ * q_lo) ≤
      -cNeg)
    (htyp_band : ∀ q ∈ Icc q_lo q_hi,
      2 * c₀ ≤ vProf ((k : ℝ) * α₁ * q) ∧
      (βMin + ε₀) * vProf ((k : ℝ) * α₁ * q) ≤ hProf ((k : ℝ) * α₁ * q) / (k : ℝ) ∧
      hProf ((k : ℝ) * α₁ * q) / (k : ℝ) ≤ (1 - 2 * ε₀) * vProf ((k : ℝ) * α₁ * q))
    (hnorm : ∀ r ∈ Finset.range (R + 1),
      let qr := q_lo + ((r : ℝ) / (R : ℝ)) * (1 - q_lo)
      |peelNorm (k * m) k (Nat.floor ((m : ℝ) * (1 - qr ^ ((k : ℝ) / ((k : ℝ) - 1))))) - qr| ≤ δ)
    {x : Fin (k * m) → Fin n} {π : Equiv.Perm (Fin (k * m))}
    (hmart_ok : ∀ r ∈ Finset.range (R + 1),
      let qr := q_lo + ((r : ℝ) / (R : ℝ)) * (1 - q_lo)
      let jr := Nat.floor ((m : ℝ) * (1 - qr ^ ((k : ℝ) / ((k : ℝ) - 1))))
      |peelStoppedMartingale x π jr - ((k * m + 1 : ℕ) : ℝ)| < δ * ((k * m : ℕ) : ℝ))
    (hsuff_ok : ∀ s ∈ Finset.range (R + 1),
      let ts := Nat.floor ((1 - (s : ℝ) / (R : ℝ)) * ((k * m : ℕ) : ℝ))
      let μ := ((k * m - ts : ℕ) : ℝ) / (n : ℝ)
      |(suffixHeavyVerts x π ts : ℝ) - (n : ℝ) * vProf μ| < δ * (n : ℝ) ∧
      |(suffixHeavyHalfEdges x π ts : ℝ) - (n : ℝ) * hProf μ| < δ * (n : ℝ)) :
    c₀ * (n : ℝ) ≤ (peelStopHeavyVerts x π : ℝ) ∧
      βMin * (peelStopHeavyVerts x π : ℝ) ≤ ((m - peelStopTime x π : ℕ) : ℝ) ∧
      ((m - peelStopTime x π : ℕ) : ℝ) ≤ (1 - ε₀) * (peelStopHeavyVerts x π : ℝ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le : (m : ℝ) ≤ α₁ * (n : ℝ) := by rw [hm_eq]; exact Nat.floor_le (by positivity)
  have hm_gt : α₁ * (n : ℝ) - 1 < (m : ℝ) := by
    rw [hm_eq]; linarith [Nat.lt_floor_add_one (α₁ * (n : ℝ))]
  let qGrid : ℕ → ℝ := fun r ↦ q_lo + ((r : ℝ) / (R : ℝ)) * (1 - q_lo)
  let jGrid : ℕ → ℕ := fun r ↦ Nat.floor ((m : ℝ) * (1 - (qGrid r) ^ ((k : ℝ) / ((k : ℝ) - 1))))
  have hVH_any := fun t (ht : t ≤ k * m) ↦
    suffix_grid_to_any hk hR hm_pos hn_pos hα₁_pos hα₁_lt1 hδ_pos hR_inv hN_inv hn_kn hm_eq
      hsuff_ok ht
  have hstop_lt : peelStopTime x π < jGrid 0 := by
    have h0 : 0 ∈ Finset.range (R + 1) := Finset.mem_range.mpr (by omega)
    have hnorm0 := hnorm 0 h0; have hmart0 := mart_to_norm_q hk hm_pos hN_inv (hmart_ok 0 h0)
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero] at hnorm0 hmart0
    dsimp [jGrid, qGrid]; simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
    exact peel_stop_lt_jGrid_zero hk hn_pos hα₁_pos hα₁_lt1 hm_le hq_lo_pos hδ_cNeg hk_n_le
      hdrift_neg (fun t ht ↦ (hVH_any t ht).2) hnorm0 hmart0
  have hjR : jGrid R = 0 := by
    dsimp [jGrid, qGrid]; rw [div_self hR_pos.ne']; simp [Real.one_rpow]
  obtain ⟨r, hrR, hj_lo, hj_hi⟩ :=
    exists_anti_bracket jGrid R hR (peelStopTime x π) (by omega) (by omega)
  have hqr_lo : q_lo ≤ qGrid r := by
    have h0 : 0 ≤ (r : ℝ) / (R : ℝ) := by positivity
    dsimp [qGrid]; linarith [mul_nonneg h0 (by linarith : 0 ≤ 1 - q_lo)]
  have hqr_le1 : qGrid r ≤ 1 := by
    have h1 : (r : ℝ) / (R : ℝ) ≤ 1 :=
      (div_le_one hR_pos).mpr (by exact_mod_cast (by omega : r ≤ R))
    dsimp [qGrid]; linarith [mul_le_of_le_one_left (by linarith : 0 ≤ 1 - q_lo) h1]
  have hqr_step : qGrid (r + 1) - qGrid r ≤ δ := by
    rw [show qGrid (r + 1) - qGrid r = (1 / (R : ℝ)) * (1 - q_lo) by
      dsimp [qGrid]; rw [Nat.cast_succ, add_div]; ring]
    exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans hR_inv
  have hmq_r := mart_to_norm_q hk hm_pos hN_inv (hmart_ok r (Finset.mem_range.mpr (by omega)))
  dsimp only at hmq_r; rw [Nat.min_eq_right hj_hi] at hmq_r
  have hpn_lo := peelNorm_anti (N := k * m) (k := k) hj_hi
  have hpn_hi := peelNorm_anti (N := k * m) (k := k) hj_lo
  have hpn_r := hnorm r (Finset.mem_range.mpr (by omega))
  have hpn_r1 := hnorm (r + 1) (Finset.mem_range.mpr (by omega))
  have hqS_diff : |((k * m - peelPtr x π (peelStopTime x π) : ℕ) : ℝ) / ((k * m : ℕ) : ℝ) -
      qGrid r| ≤ 4 * δ := by rw [abs_le] at hmq_r hpn_r hpn_r1 ⊢; constructor <;> linarith
  have htS_le := peelPtr_le x π (peelStopTime x π)
  have hqr_lt_hi := peel_grid_r_lt_hi hk hn_pos hα₁_pos hα₁_lt1 hm_gt
    (lt_of_lt_of_le hq_lo_pos hqr_lo) hqr_le1 hδ_cPos hk_n_le hdrift_pos hj_hi hqS_diff
    (hVH_any _ htS_le).2
  exact peel_typical_of_band hk hn_pos hα₁_pos hα₁_lt1 (lt_of_lt_of_le hq_lo_pos hqr_lo) hβMin_pos
    hε₀_pos hβ_lt hδ_pos hδ_c₀ hδ_εc (htyp_band (qGrid r) ⟨hqr_lo, hqr_lt_hi.le⟩) hqS_diff
    (hVH_any _ htS_le)

/-- For every `k ≥ 3` and `0 ≤ α < cuckooThreshold k`, there exists a strictly larger subcritical
density `α < α₁ < cuckooThreshold k` together with constants `c₀ > 0`, `2 / k < βMin < 1 - ε₀`,
`ε₀ > 0`, and `A_peel ≥ 0` such that for all sufficiently large `n` and `k ≤ n`, the probability
under `kLeftRegularMeasure ⌊α₁ n⌋ n k hkn` that the 2-core violates
`c₀ n ≤ |V_core|` or `βMin |V_core| ≤ |E_core| ≤ (1 - ε₀) |V_core|` is at most `A_peel / n`. -/
theorem KLeftRegularConfig.exists_subcritical_twoCore_typical_prob_le
    {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_lt : α < cuckooThreshold k) :
    ∃ (α₁ c₀ βMin ε₀ A_peel : ℝ),
      α < α₁ ∧ α₁ < cuckooThreshold k ∧
      0 < c₀ ∧ 2 / (k : ℝ) < βMin ∧ 0 < ε₀ ∧ βMin < 1 - ε₀ ∧ 0 ≤ A_peel ∧
      ∀ᶠ n in Filter.atTop, ∀ (hkn : k ≤ n),
        (ProbabilityTheory.kLeftRegularMeasure (Nat.floor (α₁ * (n : ℝ))) n k hkn).real
          {ω | ¬ (c₀ * (n : ℝ) ≤ ((twoCoreRight ω).card : ℝ) ∧
            βMin * ((twoCoreRight ω).card : ℝ) ≤ ((twoCoreLeft ω).card : ℝ) ∧
            ((twoCoreLeft ω).card : ℝ) ≤ (1 - ε₀) * ((twoCoreRight ω).card : ℝ))} ≤
          A_peel / (n : ℝ) := by
  classical
  obtain ⟨_ξ₀, α₁, qStar, δq, cPos, cNeg, c₀, βMin, ε₀,
    _hξ₀, ⟨_, hα_lt_α₁, hα₁_lt⟩, ⟨_, _hqStar_pos, _hqStar_lt1⟩,
    ⟨hδq_pos, hδq_half, hqStar_add_lt1⟩, ⟨hcPos, hcNeg, hc₀, hβMin_lo, hε₀_pos, hβ_lt⟩,
    hdrift_pos₀, hdrift_neg₀, htyp_band₀⟩ := exists_subcritical_twoCore_params hk hα_lt
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα₁_pos : 0 < α₁ := lt_of_le_of_lt hα_nonneg hα_lt_α₁
  have hα₁_lt1 : α₁ < 1 := hα₁_lt.trans (cuckooThreshold_lt_one hk)
  have hβMin_pos : 0 < βMin := lt_trans (by positivity) hβMin_lo
  have hq_lo_pos : 0 < qStar - δq := by linarith
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1); have hp_pos : 0 < p := div_pos hk_pos (by linarith)
  set ε_rem : ℝ := (qStar - δq) ^ p
  have hε_rem_pos : 0 < ε_rem := Real.rpow_pos_of_pos hq_lo_pos p
  have hε_rem_le1 : ε_rem ≤ 1 := Real.rpow_le_one hq_lo_pos.le (by linarith) hp_pos.le
  set δ : ℝ := min (min cPos cNeg) (min c₀ (ε₀ * c₀)) / (20 * (k : ℝ))
  have hδ_pos : 0 < δ := div_pos (lt_min (lt_min hcPos hcNeg) (lt_min hc₀ (mul_pos hε₀_pos hc₀)))
    (by positivity)
  have hmul_lt : ∀ {a c : ℝ}, 0 ≤ a → a < 20 * (k : ℝ) → 0 < c → δ ≤ c / (20 * (k : ℝ)) →
      a * δ < c := fun {a c} ha0 ha hc hd ↦ by
    have h1 := mul_le_mul_of_nonneg_left hd ha0
    rw [show a * (c / (20 * (k : ℝ))) = (a / (20 * (k : ℝ))) * c by ring] at h1
    exact h1.trans_lt (mul_lt_of_lt_one_left hc ((div_lt_one (by positivity)).mpr ha))
  have hδ_cPos : (3 + 12 * (k : ℝ)) * δ < cPos := hmul_lt (by positivity) (by linarith) hcPos
    (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by positivity))
  have hδ_cNeg : (3 + 10 * (k : ℝ)) * δ < cNeg := hmul_lt (by positivity) (by linarith) hcNeg
    (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by positivity))
  have hδ_c₀ : (2 + 12 * (k : ℝ)) * δ ≤ c₀ := (hmul_lt (by positivity) (by linarith) hc₀
    (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by positivity))).le
  have hδ_εc : (2 + 12 * (k : ℝ)) * δ ≤ ε₀ * c₀ := (hmul_lt (by positivity) (by linarith)
    (mul_pos hε₀_pos hc₀)
    (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity))).le
  set R : ℕ := Nat.ceil (1 / δ) + 1; have hR : 1 ≤ R := Nat.le_add_left 1 _
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_inv : 1 / (R : ℝ) ≤ δ := by
    have h1 : 1 / δ ≤ (R : ℝ) := (Nat.le_ceil (1 / δ)).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_le_iff₀ hR_pos]; linarith [(div_le_iff₀ hδ_pos).mp h1]
  set C_mart : ℝ := (4 * (k : ℝ) / (ε_rem ^ 4 * δ ^ 2)) / ((k : ℝ) * α₁ / 2)
  set C_bb : ℝ := 16 * (1 + (k : ℝ) + (k : ℝ) ^ 2) / δ ^ 2
  set C_peel : ℝ := ((R + 1 : ℕ) : ℝ) * (C_mart + C_bb)
  refine ⟨α₁, c₀, βMin, ε₀, Real.exp (2 * (k : ℝ) ^ 2) * C_peel,
    hα_lt_α₁, hα₁_lt, hc₀, hβMin_lo, hε₀_pos, hβ_lt,
    by dsimp [C_peel, C_mart, C_bb]; positivity, ?_⟩
  have hdrift_pos : ∀ q ∈ Icc (qStar + δq) 1,
      cPos ≤ (k : ℝ) * α₁ * q ^ p - hProf ((k : ℝ) * α₁ * q) := fun q hq ↦ by
    simpa only [hProf, show -((k : ℝ) * α₁ * q) = -(k : ℝ) * α₁ * q by ring] using hdrift_pos₀ q hq
  have hdrift_neg : (k : ℝ) * α₁ * (qStar - δq) ^ p - hProf ((k : ℝ) * α₁ * (qStar - δq)) ≤
      -cNeg := by
    simpa only [hProf, show -((k : ℝ) * α₁ * (qStar - δq)) = -(k : ℝ) * α₁ * (qStar - δq) by ring]
      using hdrift_neg₀
  have htyp_band : ∀ q ∈ Icc (qStar - δq) (qStar + δq),
      2 * c₀ ≤ vProf ((k : ℝ) * α₁ * q) ∧
      (βMin + ε₀) * vProf ((k : ℝ) * α₁ * q) ≤ hProf ((k : ℝ) * α₁ * q) / (k : ℝ) ∧
      hProf ((k : ℝ) * α₁ * q) / (k : ℝ) ≤ (1 - 2 * ε₀) * vProf ((k : ℝ) * α₁ * q) := fun q hq ↦ by
    have he : hProf ((k : ℝ) * α₁ * q) / (k : ℝ) = α₁ * q * (1 - Real.exp (-(k : ℝ) * α₁ * q)) := by
      simp only [hProf, show -((k : ℝ) * α₁ * q) = -(k : ℝ) * α₁ * q by ring]
      field_simp [hk_pos.ne']
    rw [he]; simpa only [vProf, show -((k : ℝ) * α₁ * q) = -(k : ℝ) * α₁ * q by ring]
      using htyp_band₀ q hq
  set B_real : ℝ := max (max (2 / α₁) (4 * (k : ℝ) / (ε_rem * (k : ℝ) * α₁)))
    (max (4 * (1 / (ε_rem * α₁) + 1 / (ε_rem ^ 2 * α₁)) / δ)
      (max (4 * ((k : ℝ) + (k : ℝ) * ((k : ℝ) + 1)) / δ)
        (max (2 * ((k : ℝ) + 1) / δ) (2 / (δ * (k : ℝ) * α₁)))))
  rw [Filter.eventually_atTop]
  refine ⟨max (max 2 (2 * k ^ 2)) (Nat.ceil B_real + 1), fun n hn hkn ↦ ?_⟩
  simp only [max_le_iff] at hn; obtain ⟨⟨hn2, h2k2⟩, hnB⟩ := hn
  have hB_le : B_real ≤ (n : ℝ) := (Nat.le_ceil B_real).trans (Nat.cast_le.mpr (by omega))
  simp only [B_real, max_le_iff] at hB_le; obtain ⟨⟨hB1, hB2⟩, hB3, hB4, hB5, hB6⟩ := hB_le
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set m : ℕ := Nat.floor (α₁ * (n : ℝ))
  have hm_ge_half : (α₁ / 2) * (n : ℝ) ≤ (m : ℝ) := by
    linarith [Nat.lt_floor_add_one (α₁ * (n : ℝ)), (div_le_iff₀ hα₁_pos).mp hB1]
  have hm_pos : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm_ge_half)
  have hmn : m ≤ n := Nat.cast_le (α := ℝ).mp
    ((Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left hn_rpos.le hα₁_lt1.le))
  have hN_ge_half : ((k : ℝ) * α₁ / 2) * (n : ℝ) ≤ ((k * m : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; linarith [mul_le_mul_of_nonneg_left hm_ge_half hk_pos.le]
  have hN_rpos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hN_ge_half
  have hN_2k : 2 * (k : ℝ) ≤ ε_rem * ((k * m : ℕ) : ℝ) := by
    have := (div_le_iff₀ (show 0 < ε_rem * (k : ℝ) * α₁ by positivity)).mp hB2
    linarith [mul_le_mul_of_nonneg_left hN_ge_half hε_rem_pos.le]
  have hN_inv : 1 / ((k * m : ℕ) : ℝ) ≤ δ := by
    have := (div_le_iff₀ (show 0 < δ * (k : ℝ) * α₁ by positivity)).mp hB6
    rw [div_le_iff₀ hN_rpos]; linarith [mul_le_mul_of_nonneg_left hN_ge_half hδ_pos.le]
  have hbias_n : 4 * ((k : ℝ) + (k : ℝ) * ((k : ℝ) + 1)) ≤ δ * (n : ℝ) := by
    linarith [(div_le_iff₀ hδ_pos).mp hB4]
  have hn_kn : 2 * ((k : ℝ) + 1) ≤ δ * (n : ℝ) := by linarith [(div_le_iff₀ hδ_pos).mp hB5]
  have hk_n_le : (k : ℝ) / (n : ℝ) ≤ δ := by rw [div_le_iff₀ hn_rpos]; linarith
  have herr_sum : 1 / (ε_rem * (m : ℝ)) + (k : ℝ) / (ε_rem ^ 2 * ((k * m : ℕ) : ℝ)) ≤ δ := by
    have h1 : 1 / (ε_rem * (m : ℝ)) ≤ 2 / (ε_rem * α₁ * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hm_ge_half hε_rem_pos.le]
    have h2 : (k : ℝ) / (ε_rem ^ 2 * ((k * m : ℕ) : ℝ)) ≤ 2 / (ε_rem ^ 2 * α₁ * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 := mul_le_mul_of_nonneg_left hN_ge_half (sq_pos_of_pos hε_rem_pos).le
      linarith [show (k : ℝ) * (ε_rem ^ 2 * α₁ * (n : ℝ)) =
        2 * (ε_rem ^ 2 * (((k : ℝ) * α₁ / 2) * (n : ℝ))) by ring]
    have hB3' : 4 * (1 / (ε_rem * α₁) + 1 / (ε_rem ^ 2 * α₁)) ≤ δ * (n : ℝ) := by
      linarith [(div_le_iff₀ hδ_pos).mp hB3]
    have h3 : 2 / (ε_rem * α₁ * (n : ℝ)) + 2 / (ε_rem ^ 2 * α₁ * (n : ℝ)) ≤ δ := by
      rw [show 2 / (ε_rem * α₁ * (n : ℝ)) + 2 / (ε_rem ^ 2 * α₁ * (n : ℝ)) =
          (2 * (1 / (ε_rem * α₁) + 1 / (ε_rem ^ 2 * α₁))) / (n : ℝ) by
        field_simp [hε_rem_pos.ne', hα₁_pos.ne', hn_rpos.ne'], div_le_iff₀ hn_rpos]
      have : 0 ≤ 1 / (ε_rem * α₁) + 1 / (ε_rem ^ 2 * α₁) := by positivity
      linarith
    linarith
  let qGrid : ℕ → ℝ := fun r ↦ (qStar - δq) + ((r : ℝ) / (R : ℝ)) * (1 - (qStar - δq))
  let jGrid : ℕ → ℕ := fun r ↦ Nat.floor ((m : ℝ) * (1 - (qGrid r) ^ p))
  let tGrid : ℕ → ℕ := fun s ↦ Nat.floor ((1 - (s : ℝ) / (R : ℝ)) * ((k * m : ℕ) : ℝ))
  have hjGrid_props : ∀ r ∈ Finset.range (R + 1),
      k * jGrid r ≤ k * m ∧ ε_rem * ((k * m : ℕ) : ℝ) ≤ ((k * m - k * jGrid r : ℕ) : ℝ) ∧
      |peelNorm (k * m) k (jGrid r) - qGrid r| ≤ δ := fun r hr ↦ by
    have h0 : 0 ≤ (r : ℝ) / (R : ℝ) := by positivity
    have h1 : (r : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hR_pos).mpr
      (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    have hlo : qStar - δq ≤ qGrid r := by
      dsimp [qGrid]; linarith [mul_nonneg h0 (by linarith : 0 ≤ 1 - (qStar - δq))]
    have hhi : qGrid r ≤ 1 := by
      dsimp [qGrid]; linarith [mul_le_of_le_one_left (by linarith : 0 ≤ 1 - (qStar - δq)) h1]
    exact peelNorm_jGrid_approx hk hm_pos hε_rem_pos hε_rem_le1 (lt_of_lt_of_le hq_lo_pos hlo)
      hhi (Real.rpow_le_rpow hq_lo_pos.le hlo hp_pos.le) hN_2k herr_sum
  let Q : ℕ → ℕ → Prop := fun e v ↦
    ¬ (c₀ * (n : ℝ) ≤ (v : ℝ) ∧ βMin * (v : ℝ) ≤ (e : ℝ) ∧ (e : ℝ) ≤ (1 - ε₀) * (v : ℝ))
  let BadMart : ℕ → Finset ((Fin (k * m) → Fin n) × Equiv.Perm (Fin (k * m))) := fun r ↦
    Finset.univ.filter fun p ↦
      δ * ((k * m : ℕ) : ℝ) ≤ |peelStoppedMartingale p.1 p.2 (jGrid r) - ((k * m + 1 : ℕ) : ℝ)|
  let BadSuff : ℕ → Finset ((Fin (k * m) → Fin n) × Equiv.Perm (Fin (k * m))) := fun s ↦
    let μ := ((k * m - tGrid s : ℕ) : ℝ) / (n : ℝ)
    Finset.univ.filter fun p ↦
      δ * (n : ℝ) ≤ |(suffixHeavyVerts p.1 p.2 (tGrid s) : ℝ) -
        (n : ℝ) * (1 - Real.exp (-μ) - μ * Real.exp (-μ))| ∨
      δ * (n : ℝ) ≤ |(suffixHeavyHalfEdges p.1 p.2 (tGrid s) : ℝ) -
        (n : ℝ) * μ * (1 - Real.exp (-μ))|
  have hpeel_sub : (Finset.univ.filter fun p : (Fin (k * m) → Fin n) × Equiv.Perm (Fin (k * m)) ↦
      Q (m - peelStopTime p.1 p.2) (peelStopHeavyVerts p.1 p.2)) ⊆
      ((Finset.range (R + 1)).biUnion BadMart) ∪ ((Finset.range (R + 1)).biUnion BadSuff) := by
    intro p hp; by_contra hnot
    simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hnot
    exact (Finset.mem_filter.mp hp).2 (peel_grid_good_typical hk hR hm_pos hn_pos rfl
      hα₁_pos hα₁_lt1 hq_lo_pos (by linarith) hβMin_pos hε₀_pos hβ_lt hδ_pos hR_inv hN_inv hn_kn
      hk_n_le hδ_cPos hδ_cNeg hδ_c₀ hδ_εc hdrift_pos hdrift_neg htyp_band
      (fun r hr ↦ (hjGrid_props r hr).2.2)
      (fun r hr ↦ by
        simpa only [BadMart, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] using hnot.1 r hr)
      (fun s hs ↦ by
        have := hnot.2 s hs
        simp only [BadSuff, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le] at this
        simpa only [vProf, hProf, mul_assoc] using this))
  have hpeel_prob : ((Finset.univ.filter fun p : (Fin (k * m) → Fin n) × Equiv.Perm (Fin (k * m)) ↦
      Q (m - peelStopTime p.1 p.2) (peelStopHeavyVerts p.1 p.2)).card : ℝ) /
      ((n : ℝ) ^ (k * m) * ((k * m).factorial : ℝ)) ≤ C_peel / (n : ℝ) := by
    have hden_pos : 0 < (n : ℝ) ^ (k * m) * ((k * m).factorial : ℝ) :=
      mul_pos (pow_pos hn_rpos (k * m)) (Nat.cast_pos.mpr (Nat.factorial_pos (k * m)))
    have hcard_ub : ((Finset.univ.filter fun p : (Fin (k * m) → Fin n) × Equiv.Perm (Fin (k * m)) ↦
        Q (m - peelStopTime p.1 p.2) (peelStopHeavyVerts p.1 p.2)).card : ℝ) ≤
        (∑ r ∈ Finset.range (R + 1), ((BadMart r).card : ℝ)) +
        (∑ s ∈ Finset.range (R + 1), ((BadSuff s).card : ℝ)) := by
      exact_mod_cast (Finset.card_le_card hpeel_sub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
    refine ((div_le_div_of_nonneg_right hcard_ub hden_pos.le).trans_eq
      (by rw [add_div, Finset.sum_div, Finset.sum_div])).trans ((add_le_add
        (Finset.sum_le_sum (g := fun _ ↦ C_mart / (n : ℝ)) fun r hr ↦ ?_)
        (Finset.sum_le_sum (g := fun _ ↦ C_bb / (n : ℝ)) fun s _ ↦ ?_)).trans_eq ?_)
    · obtain ⟨hkj, hrem, _⟩ := hjGrid_props r hr
      refine (peel_martingale_prod_chebyshev_le hk (by omega : 1 ≤ n)
        hε_rem_pos hε_rem_le1 hδ_pos hN_2k hkj hrem).trans ?_
      rw [show C_mart / (n : ℝ) = (4 * (k : ℝ) / (ε_rem ^ 4 * δ ^ 2)) /
          (((k : ℝ) * α₁ / 2) * (n : ℝ)) by dsimp [C_mart]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hN_ge_half
    · have ht_le : tGrid s ≤ k * m := Nat.floor_le_of_le (by
        have h0 : 0 ≤ (s : ℝ) / (R : ℝ) := by positivity
        linarith [mul_le_of_le_one_left hN_rpos.le (by linarith : 1 - (s : ℝ) / (R : ℝ) ≤ 1)])
      exact suffixHeavy_chebyshev_le hn2 (Nat.mul_le_mul_left k hmn) ht_le hδ_pos hbias_n
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, C_peel, C_mart, C_bb]; ring
  rw [peel_core_prob_eq_tuple_core_prob hk hn_pos Q] at hpeel_prob
  exact (kLeftRegularMeasure_le_exp_mul_tuple_prob hkn h2k2 hmn
    (P := fun ω ↦ Q (twoCoreLeft ω).card (twoCoreRight ω).card)
    (P_tup := fun g ↦ Q (tupleTwoCoreLeft g).card (tupleTwoCoreRight g).card)
    (fun g hg hP ↦ by
      rwa [tupleTwoCoreLeft_eq_twoCoreLeft g hg,
        tupleTwoCoreRight_eq_twoCoreRight g hg])).trans
    ((mul_le_mul_of_nonneg_left hpeel_prob (Real.exp_pos _).le).trans_eq (by ring))

end MainTheorem

end SimpleGraph
