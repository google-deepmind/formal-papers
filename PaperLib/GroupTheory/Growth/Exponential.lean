module

public import PaperLib.GroupTheory.Geometric.WreathProduct.Basic
public import PaperLib.GroupTheory.Growth.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce

import PaperLib.Geometry.Group.WordMetric
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Free Subsemigroups, Free-Group Growth Series, and Exponential Growth Criteria

Free-subsemigroup and uniform free pairs (`Monoid.IsFreeSubsemigroupPair`,
`Monoid.IsUniformFreePair`), Klein's semigroup ping-pong criterion
(`Monoid.isFreeSubsemigroupPair_of_pingPong`), quantitative Fekete rate bounds, finite generation,
order-`4` torsion, and exact growth dichotomies for `Matrix.SpecialLinearGroup (Fin n) ℤ`,
spherical enumeration, rational growth power series in `PowerSeries ℤ`, and exact Fekete rate
`2 * |α| - 1` for `FreeGroup α`, and exponential word growth of restricted wreath products `A ≀ ℤ`
and the lamplighter group `(ℤ/2ℤ) ≀ ℤ` (finitely generated, metabelian, elementary amenable, not
polycyclic, and of exponential growth).

## Main declarations

* `Monoid.boolWordEval`, `Monoid.finBoolWordEval`, `Monoid.IsFreeSubsemigroupPair`,
  `Monoid.IsUniformFreePair`, `Monoid.isFreeSubsemigroupPair_of_pingPong`.
* `Group.two_pow_le_wordGrowth_of_isUniformFreePair`,
  `Group.two_le_growthRate_of_isUniformFreePair`,
  `Group.rpow_two_inv_le_growthRate_of_isUniformFreePair`,
  `Group.HasExponentialGrowth.of_isUniformFreePair`,
  `Group.HasExponentialGrowth.of_isFreeSubsemigroupPair`.
* `Group.instFGSpecialLinearGroupInt`,
  `Matrix.SpecialLinearGroup.isFreeSubsemigroupPair_transvection_fin`,
  `Matrix.SpecialLinearGroup.exists_orderOf_eq_four_int`,
  `Group.hasExponentialGrowth_specialLinearGroup_int_iff`,
  `Group.hasPolynomialGrowth_specialLinearGroup_int_iff`.
* `FreeGroup.stdGenFinset`, `FreeGroup.wordLength_stdGenFinset`,
  `FreeGroup.sphericalGrowth_stdGenFinset_succ`,
  `FreeGroup.one_sub_mul_sphericalGrowthSeries_stdGenFinset`,
  `FreeGroup.one_sub_X_mul_one_sub_mul_ballGrowthSeries_stdGenFinset`,
  `FreeGroup.growthRate_stdGenFinset`, `Group.hasExponentialGrowth_freeGroup_iff`,
  `Group.hasPolynomialGrowth_freeGroup_iff`.
* `StandardRestrictedWreathProduct.instFG`,
  `StandardRestrictedWreathProduct.isFreeSubsemigroupPair_single_mul_shift`,
  `StandardRestrictedWreathProduct.instHasExponentialGrowthInt`,
  `RestrictedBase.not_fg`, `RestrictedWreathProduct.not_isPolycyclic`,
  `StandardRestrictedWreathProduct.instIsSolvableLamplighter`,
  `StandardRestrictedWreathProduct.isElementaryAmenable_lamplighter`,
  `StandardRestrictedWreathProduct.not_isPolycyclic_lamplighter`,
  `StandardRestrictedWreathProduct.lamplighter_package`.

## References

* Niccolò Castronuovo, *On the number of fixed points of the map $\gamma$*, arXiv:2102.02739
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Pointwise Topology

/-! ### 1. Free-Subsemigroup Pairs, Uniform Free Pairs, and Semigroup Ping-Pong -/

namespace Monoid

section FreePairs
variable {M : Type*} [Monoid M]

/-- Evaluation of a binary word `w : List Bool` on a pair of monoid elements `a, b : M`, mapping
`true ↦ a` and `false ↦ b` and multiplying in list order. -/
def boolWordEval (a b : M) (w : List Bool) : M := (w.map fun bit ↦ cond bit a b).prod

/-- Definitional unfolding of `Monoid.boolWordEval`. -/
theorem boolWordEval_def (a b : M) (w : List Bool) :
    boolWordEval a b w = (w.map fun bit ↦ cond bit a b).prod := by rfl

@[simp, grind =] theorem boolWordEval_nil (a b : M) : boolWordEval a b [] = 1 := by rfl

@[simp, grind =] theorem boolWordEval_cons (a b : M) (bit : Bool) (w : List Bool) :
    boolWordEval a b (bit :: w) = cond bit a b * boolWordEval a b w := by simp [boolWordEval_def]

/-- Binary-word evaluation is multiplicative under list concatenation. -/
theorem boolWordEval_append (a b : M) (w₁ w₂ : List Bool) :
    boolWordEval a b (w₁ ++ w₂) = boolWordEval a b w₁ * boolWordEval a b w₂ := by
  simp [boolWordEval_def]

private lemma boolWordEval_map_not (a b : M) :
    ∀ w : List Bool, boolWordEval a b (w.map Bool.not) = boolWordEval b a w
  | [] => rfl
  | bit :: w => by cases bit <;> simp [boolWordEval_map_not a b w]

/-- Fixed-length binary-word evaluation `(Fin n → Bool) → M` on `a, b : M`, defined as
`boolWordEval a b (List.ofFn w)`. -/
def finBoolWordEval (a b : M) {n : ℕ} (w : Fin n → Bool) : M := boolWordEval a b (List.ofFn w)

/-- Definitional unfolding of `Monoid.finBoolWordEval`. -/
theorem finBoolWordEval_def (a b : M) {n : ℕ} (w : Fin n → Bool) :
    finBoolWordEval a b w = boolWordEval a b (List.ofFn w) := by rfl

@[simp, grind =] theorem finBoolWordEval_zero (a b : M) (w : Fin 0 → Bool) :
    finBoolWordEval a b w = 1 := by simp [finBoolWordEval_def]

/-- Head-tail decomposition of `Monoid.finBoolWordEval` on `Fin (n + 1) → Bool`. -/
theorem finBoolWordEval_succ (a b : M) {n : ℕ} (w : Fin (n + 1) → Bool) :
    finBoolWordEval a b w = cond (w 0) a b * finBoolWordEval a b (fun i ↦ w i.succ) := by
  rw [finBoolWordEval_def, List.ofFn_succ, boolWordEval_cons, ← finBoolWordEval_def]

/-- Two elements `a, b : M` form a **free subsemigroup pair** if `Monoid.boolWordEval a b` is
injective across all finite binary words `List Bool`. -/
def IsFreeSubsemigroupPair (a b : M) : Prop := Function.Injective (boolWordEval a b)

/-- Definitional unfolding of `Monoid.IsFreeSubsemigroupPair`. -/
theorem isFreeSubsemigroupPair_def (a b : M) :
    IsFreeSubsemigroupPair a b = Function.Injective (boolWordEval a b) := by rfl

@[simp, grind =] theorem isFreeSubsemigroupPair_iff {a b : M} :
    IsFreeSubsemigroupPair a b ↔ Function.Injective (boolWordEval a b) := by rfl

/-- Two elements `a, b : M` form a **uniform free pair** if for every fixed length `n : ℕ`,
`Monoid.finBoolWordEval a b` is injective on `Fin n → Bool`. -/
def IsUniformFreePair (a b : M) : Prop :=
  ∀ n : ℕ, Function.Injective (@finBoolWordEval M _ a b n)

/-- Definitional unfolding of `Monoid.IsUniformFreePair`. -/
theorem isUniformFreePair_def (a b : M) :
    IsUniformFreePair a b = ∀ n : ℕ, Function.Injective (@finBoolWordEval M _ a b n) := by rfl

@[simp, grind =] theorem isUniformFreePair_iff {a b : M} :
    IsUniformFreePair a b ↔ ∀ n : ℕ, Function.Injective (@finBoolWordEval M _ a b n) := by rfl

/-- Every free subsemigroup pair in `M` is a uniform free pair. -/
theorem IsFreeSubsemigroupPair.isUniformFreePair {a b : M} (h : IsFreeSubsemigroupPair a b) :
    IsUniformFreePair a b := fun _ _ _ heq ↦ List.ofFn_injective (h heq)

private lemma bool_not_injective : Function.Injective Bool.not :=
  fun b₁ b₂ h ↦ by cases b₁ <;> cases b₂ <;> simp at h ⊢

/-- Symmetry of `Monoid.IsFreeSubsemigroupPair`. -/
theorem IsFreeSubsemigroupPair.symm {a b : M} (h : IsFreeSubsemigroupPair a b) :
    IsFreeSubsemigroupPair b a := fun w₁ w₂ heq ↦
  List.map_injective_iff.mpr bool_not_injective
    (h ((boolWordEval_map_not a b w₁).trans (heq.trans (boolWordEval_map_not a b w₂).symm)))

/-- Symmetry of `Monoid.IsUniformFreePair`. -/
theorem IsUniformFreePair.symm {a b : M} (h : IsUniformFreePair a b) :
    IsUniformFreePair b a := by
  intro n w₁ w₂ heq
  have hmap : ∀ w : Fin n → Bool, finBoolWordEval a b (Bool.not ∘ w) = finBoolWordEval b a w :=
    fun w ↦ by rw [finBoolWordEval_def, finBoolWordEval_def, ← List.map_ofFn, boolWordEval_map_not]
  have hnot := h n ((hmap w₁).trans (heq.trans (hmap w₂).symm))
  exact funext fun i ↦ bool_not_injective (congrFun hnot i)

/-- The two elements of a uniform free pair are distinct. -/
theorem IsUniformFreePair.ne {a b : M} (h : IsUniformFreePair a b) : a ≠ b := fun hab ↦ by
  have heq : finBoolWordEval a b (fun _ : Fin 1 ↦ true) =
      finBoolWordEval a b (fun _ : Fin 1 ↦ false) := by simp [finBoolWordEval_succ, hab]
  exact Bool.noConfusion (congrFun (h 1 heq) 0)

/-- The two elements of a free subsemigroup pair are distinct. -/
theorem IsFreeSubsemigroupPair.ne {a b : M} (h : IsFreeSubsemigroupPair a b) : a ≠ b :=
  h.isUniformFreePair.ne

/-- Commuting elements never form a uniform free pair (length-`2` words `(true, false)` and
`(false, true)` evaluate to `a * b = b * a`). -/
theorem not_isUniformFreePair_commute {a b : M} (hab : Commute a b) : ¬ IsUniformFreePair a b := by
  intro h
  let w₁ : Fin 2 → Bool := Fin.cases true (fun _ ↦ false)
  let w₂ : Fin 2 → Bool := Fin.cases false (fun _ ↦ true)
  have heval : finBoolWordEval a b w₁ = finBoolWordEval a b w₂ := by
    rw [finBoolWordEval_succ, finBoolWordEval_succ, finBoolWordEval_zero, mul_one,
      finBoolWordEval_succ, finBoolWordEval_succ, finBoolWordEval_zero, mul_one]
    exact hab.eq
  exact Bool.noConfusion (congrFun (h 2 heval) 0)

/-- Commuting elements never form a free subsemigroup pair. -/
theorem not_isFreeSubsemigroupPair_commute {a b : M} (hab : Commute a b) :
    ¬ IsFreeSubsemigroupPair a b := fun h ↦ not_isUniformFreePair_commute hab h.isUniformFreePair
end FreePairs

section PingPong
private lemma boolWordEval_smul_mem_union {M X : Type*} [Monoid M] [MulAction M X]
    {a b : M} {U_a U_b : Set X} {x₀ : X} (ha : ∀ x ∈ U_a ∪ U_b ∪ {x₀}, a • x ∈ U_a)
    (hb : ∀ x ∈ U_a ∪ U_b ∪ {x₀}, b • x ∈ U_b) :
    ∀ w : List Bool, boolWordEval a b w • x₀ ∈ U_a ∪ U_b ∪ {x₀}
  | [] => by simp
  | true :: u => Or.inl (Or.inl (by
      rw [boolWordEval_cons, Bool.cond_true, mul_smul]
      exact ha _ (boolWordEval_smul_mem_union ha hb u)))
  | false :: u => Or.inl (Or.inr (by
      rw [boolWordEval_cons, Bool.cond_false, mul_smul]
      exact hb _ (boolWordEval_smul_mem_union ha hb u)))

private lemma boolWordEval_cons_smul_mem {M X : Type*} [Monoid M] [MulAction M X]
    {a b : M} {U_a U_b : Set X} {x₀ : X} (ha : ∀ x ∈ U_a ∪ U_b ∪ {x₀}, a • x ∈ U_a)
    (hb : ∀ x ∈ U_a ∪ U_b ∪ {x₀}, b • x ∈ U_b) (bit : Bool) (u : List Bool) :
    boolWordEval a b (bit :: u) • x₀ ∈ cond bit U_a U_b := by
  have hu := boolWordEval_smul_mem_union ha hb u
  cases bit
  · rw [boolWordEval_cons, Bool.cond_false, Bool.cond_false, mul_smul]; exact hb _ hu
  · rw [boolWordEval_cons, Bool.cond_true, Bool.cond_true, mul_smul]; exact ha _ hu

/-- **Klein's semigroup ping-pong lemma**: if a left-cancellative monoid `M` acts on `X` and
`a, b : M` map `U_a ∪ U_b ∪ {x₀}` into disjoint subsets `U_a, U_b` avoiding `x₀`, then `(a, b)`
is a free subsemigroup pair in `M`. -/
theorem isFreeSubsemigroupPair_of_pingPong {M X : Type*} [Monoid M] [IsLeftCancelMul M]
    [MulAction M X] {a b : M} {U_a U_b : Set X} {x₀ : X}
    (hdisj : Disjoint U_a U_b) (hx₀a : x₀ ∉ U_a) (hx₀b : x₀ ∉ U_b)
    (ha : ∀ x ∈ U_a ∪ U_b ∪ {x₀}, a • x ∈ U_a) (hb : ∀ x ∈ U_a ∪ U_b ∪ {x₀}, b • x ∈ U_b) :
    IsFreeSubsemigroupPair a b := by
  have hx₀_not : ∀ bit : Bool, x₀ ∉ cond bit U_a U_b := fun bit ↦ by cases bit <;> assumption
  intro w₁; induction w₁ with
  | nil =>
    rintro (_ | ⟨bit₂, u₂⟩) heq
    · rfl
    · have hpt := congrArg (· • x₀) heq; rw [boolWordEval_nil, one_smul] at hpt
      exact (hx₀_not bit₂ (hpt ▸ boolWordEval_cons_smul_mem ha hb bit₂ u₂)).elim
  | cons bit₁ u₁ ih =>
    rintro (_ | ⟨bit₂, u₂⟩) heq
    · have hpt := congrArg (· • x₀) heq; rw [boolWordEval_nil, one_smul] at hpt
      exact (hx₀_not bit₁ (hpt.symm ▸ boolWordEval_cons_smul_mem ha hb bit₁ u₁)).elim
    · have hmem₁ := boolWordEval_cons_smul_mem ha hb bit₁ u₁
      have hmem₂ : boolWordEval a b (bit₁ :: u₁) • x₀ ∈ cond bit₂ U_a U_b :=
        congrArg (· • x₀) heq ▸ boolWordEval_cons_smul_mem ha hb bit₂ u₂
      have hbit : bit₁ = bit₂ := by
        cases bit₁ <;> cases bit₂
        · rfl
        · exact (Set.disjoint_left.mp hdisj hmem₂ hmem₁).elim
        · exact (Set.disjoint_left.mp hdisj hmem₁ hmem₂).elim
        · rfl
      subst hbit; rw [boolWordEval_cons, boolWordEval_cons] at heq
      exact congrArg (List.cons bit₁) (ih (mul_left_cancel heq))
end PingPong
end Monoid

namespace Group

section FreePairGrowth
variable {G : Type*} [Group G]
private lemma finBoolWordEval_mem_wordBall [DecidableEq G] (a b : G) :
    ∀ {n : ℕ} (w : Fin n → Bool), Monoid.finBoolWordEval a b w ∈ wordBall ({a, b} : Finset G) n
  | 0, _ => by simp
  | n + 1, w => by
    have hball : wordBall ({a, b} : Finset G) (n + 1) =
        symmUnitFinset ({a, b} : Finset G) * wordBall ({a, b} : Finset G) n := by
      rw [Nat.add_comm n 1, wordBall_add, wordBall_one]
    rw [Monoid.finBoolWordEval_succ, hball]
    refine Finset.mul_mem_mul ?_ (finBoolWordEval_mem_wordBall a b (fun i ↦ w i.succ))
    apply subset_symmUnitFinset; cases w 0 <;> simp

/-- If `(a, b)` is a uniform free pair in `G`, then `2 ^ n ≤ wordGrowth {a, b} n` for every
`n : ℕ`. -/
theorem two_pow_le_wordGrowth_of_isUniformFreePair [DecidableEq G] {a b : G}
    (h : Monoid.IsUniformFreePair a b) (n : ℕ) : 2 ^ n ≤ wordGrowth ({a, b} : Finset G) n := by
  let emb : (Fin n → Bool) ↪ G := ⟨Monoid.finBoolWordEval a b, h n⟩
  have hsub : Finset.univ.map emb ⊆ wordBall ({a, b} : Finset G) n := fun g hg ↦ by
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hg; exact finBoolWordEval_mem_wordBall a b w
  calc 2 ^ n = (Finset.univ.map emb).card := by simp
    _ ≤ (wordBall ({a, b} : Finset G) n).card := Finset.card_le_card hsub
    _ = wordGrowth ({a, b} : Finset G) n := card_wordBall _ n

/-- If `(a, b)` is a uniform free pair in `G`, then `2 ≤ growthRate {a, b}`. -/
theorem two_le_growthRate_of_isUniformFreePair [DecidableEq G] {a b : G}
    (h : Monoid.IsUniformFreePair a b) : 2 ≤ growthRate ({a, b} : Finset G) := by
  refine ge_of_tendsto (tendsto_wordGrowth_rpow_inv ({a, b} : Finset G)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  calc (2 : ℝ) = ((2 ^ n : ℕ) : ℝ) ^ (n : ℝ)⁻¹ := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) n,
          ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    _ ≤ (wordGrowth ({a, b} : Finset G) n : ℝ) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast two_pow_le_wordGrowth_of_isUniformFreePair h n) (by positivity)

/-- Quantitative lower bound on `Group.growthRate S` from a uniform free pair `(a, b)` of word
length at most `k ≥ 1` over `S`: `(2 : ℝ) ^ (k : ℝ)⁻¹ ≤ growthRate S`. -/
theorem rpow_two_inv_le_growthRate_of_isUniformFreePair {S : Finset G} {k : ℕ} (hk : 1 ≤ k)
    {a b : G} (ha : a ∈ symmUnit (S : Set G) ^ k) (hb : b ∈ symmUnit (S : Set G) ^ k)
    (h : Monoid.IsUniformFreePair a b) : (2 : ℝ) ^ (k : ℝ)⁻¹ ≤ growthRate S := by
  classical
  have hsub : (({a, b} : Finset G) : Set G) ⊆ symmUnit (S : Set G) ^ k := fun g hg ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hg
    exact hg.elim (· ▸ ha) (· ▸ hb)
  have hpow : (2 : ℝ) ≤ growthRate S ^ k :=
    (two_le_growthRate_of_isUniformFreePair h).trans
      (growthRate_le_pow_of_subset_symmUnit_pow hk hsub)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  calc (2 : ℝ) ^ (k : ℝ)⁻¹ ≤ (growthRate S ^ k) ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = growthRate S := by
        rw [← Real.rpow_natCast (growthRate S) k,
          ← Real.rpow_mul (zero_le_one.trans (one_le_growthRate S)),
          mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]

/-- Every finitely generated group admitting a uniform free pair has exponential word growth. -/
theorem HasExponentialGrowth.of_isUniformFreePair [Group.FG G] {a b : G}
    (h : Monoid.IsUniformFreePair a b) : HasExponentialGrowth G := by
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp ‹Group.FG G›
  let k : ℕ := max (max (wordLength (S : Set G) a) (wordLength (S : Set G) b)) 1
  have hk : 1 ≤ k := le_max_right _ _
  have ha : a ∈ symmUnit (S : Set G) ^ k :=
    mem_symmUnit_pow_of_wordLength_le (hS ▸ Subgroup.mem_top a)
      ((le_max_left _ _).trans (le_max_left _ _))
  have hb : b ∈ symmUnit (S : Set G) ^ k :=
    mem_symmUnit_pow_of_wordLength_le (hS ▸ Subgroup.mem_top b)
      ((le_max_right _ _).trans (le_max_left _ _))
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  exact hasExponentialGrowth_iff_exists.mpr ⟨S, hS,
    (Real.one_lt_rpow (by norm_num) (inv_pos.mpr hk_pos)).trans_le
      (rpow_two_inv_le_growthRate_of_isUniformFreePair hk ha hb h)⟩

/-- Every finitely generated group admitting a free subsemigroup pair has exponential growth. -/
theorem HasExponentialGrowth.of_isFreeSubsemigroupPair [Group.FG G] {a b : G}
    (h : Monoid.IsFreeSubsemigroupPair a b) : HasExponentialGrowth G :=
  HasExponentialGrowth.of_isUniformFreePair h.isUniformFreePair
end FreePairGrowth
end Group

/-! ### 2. Finite Generation, Ping-Pong Freeness, Torsion, and Growth of `SL_n(ℤ)` -/

namespace Group

/-- For every dimension `n : ℕ`, the integral special linear group
`Matrix.SpecialLinearGroup (Fin n) ℤ` is finitely generated (by unit elementary transvections). -/
instance instFGSpecialLinearGroupInt (n : ℕ) :
    Group.FG (Matrix.SpecialLinearGroup (Fin n) ℤ) := by
  let U : Set (Matrix.SpecialLinearGroup (Fin n) ℤ) :=
    Set.range fun p : {p : Fin n × Fin n // p.1 ≠ p.2} ↦
      Matrix.SpecialLinearGroup.transvection p.property (1 : ℤ)
  refine Group.fg_iff.mpr ⟨U, top_unique ?_, Set.finite_range _⟩
  rw [← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top]
  refine (Subgroup.closure_le _).mpr fun _ ⟨⟨i, j, hij, c⟩, hx⟩ ↦ hx ▸ ?_
  rw [Matrix.TransvectionStruct.toSpecialLinearGroup_mk]
  have hzpow := Subgroup.zpow_mem (Subgroup.closure U)
    (Subgroup.subset_closure ⟨⟨(i, j), hij⟩, rfl⟩) c
  rwa [Matrix.SpecialLinearGroup.transvection_zpow, zsmul_one] at hzpow
end Group

namespace Matrix.SpecialLinearGroup

section PingPongAndTorsion
/-- In `Matrix.SpecialLinearGroup ι ℤ` over any finite decidable index type `ι`, the unit
elementary transvections at any distinct pair `i ≠ j` form a free subsemigroup pair. -/
theorem isFreeSubsemigroupPair_transvection {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) : Monoid.IsFreeSubsemigroupPair
      (transvection hij (1 : ℤ)) (transvection hij.symm (1 : ℤ)) := by
  let x₀ : ι → ℤ := fun _ ↦ 1
  let U_a : Set (ι → ℤ) := {v | 0 < v j ∧ v j < v i}
  let U_b : Set (ι → ℤ) := {v | 0 < v i ∧ v i < v j}
  have hpos : ∀ v ∈ U_a ∪ U_b ∪ {x₀}, 0 < v i ∧ 0 < v j := by
    rintro v ((⟨hj, hji⟩ | ⟨hi, hij'⟩) | rfl)
    · exact ⟨hj.trans hji, hj⟩
    · exact ⟨hi, hi.trans hij'⟩
    · exact ⟨zero_lt_one, zero_lt_one⟩
  refine Monoid.isFreeSubsemigroupPair_of_pingPong (U_a := U_a) (U_b := U_b) (x₀ := x₀)
    (Set.disjoint_left.mpr fun _ hva hvb ↦ by dsimp [U_a, U_b] at hva hvb; omega)
    (fun h ↦ by dsimp [U_a, x₀] at h; omega) (fun h ↦ by dsimp [U_b, x₀] at h; omega)
    (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · obtain ⟨hvi, hvj⟩ := hpos v hv; dsimp [U_a]
    rw [transvection_smul_apply_self, transvection_smul_apply_of_ne hij (1 : ℤ) v hij.symm]; omega
  · obtain ⟨hvi, hvj⟩ := hpos v hv; dsimp [U_b]
    rw [transvection_smul_apply_self, transvection_smul_apply_of_ne hij.symm (1 : ℤ) v hij]; omega

/-- For `2 ≤ n`, the unit elementary transvections at `(0, 1)` and `(1, 0)` form a free
subsemigroup pair in `Matrix.SpecialLinearGroup (Fin n) ℤ`. -/
theorem isFreeSubsemigroupPair_transvection_fin {n : ℕ} (hn : 2 ≤ n) :
    Monoid.IsFreeSubsemigroupPair
      (transvection (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp) (1 : ℤ))
      (transvection (show (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ by simp) (1 : ℤ)) :=
  isFreeSubsemigroupPair_transvection (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp)

private lemma weylRot_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (v : ι → ℤ) :
    ((transvection hij (1 : ℤ) * (transvection hij.symm (1 : ℤ))⁻¹ *
        transvection hij (1 : ℤ)) • v) =
      fun k ↦ if k = i then v j else if k = j then -v i else v k := by
  have hinv : (transvection hij.symm (1 : ℤ))⁻¹ = transvection hij.symm (-1 : ℤ) := by
    simpa [zsmul_one] using transvection_zpow hij.symm (1 : ℤ) (-1)
  rw [hinv, mul_smul, mul_smul]
  let v₁ := transvection hij (1 : ℤ) • v
  let v₂ := transvection hij.symm (-1 : ℤ) • v₁
  change transvection hij (1 : ℤ) • v₂ = _
  have hv₁_i : v₁ i = v i + v j := by simp [v₁]
  have hv₁_j : v₁ j = v j := transvection_smul_apply_of_ne hij 1 v hij.symm
  have hv₂_j : v₂ j = -v i := by
    dsimp [v₂]; rw [transvection_smul_apply_self, hv₁_j, hv₁_i]; ring
  have hv₂_i : v₂ i = v i + v j :=
    (transvection_smul_apply_of_ne hij.symm (-1) v₁ hij).trans hv₁_i
  funext k; by_cases hki : k = i
  · subst hki; rw [ite_eq_left rfl, transvection_smul_apply_self, hv₂_i, hv₂_j]; ring
  · rw [ite_eq_right hki, transvection_smul_apply_of_ne hij 1 v₂ hki]; by_cases hkj : k = j
    · subst hkj; rw [ite_eq_left rfl, hv₂_j]
    · rw [ite_eq_right hkj]; dsimp [v₂, v₁]
      rw [transvection_smul_apply_of_ne hij.symm (-1) _ hkj,
        transvection_smul_apply_of_ne hij 1 v hki]

private lemma eq_one_of_forall_smul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : SpecialLinearGroup ι ℤ} (hg : ∀ v : ι → ℤ, g • v = v) : g = 1 :=
  Subtype.ext (Matrix.ext fun a b ↦ by
    simpa [SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Pi.single_apply] using congrFun (hg (Pi.single b (1 : ℤ))) a)

/-- For `2 ≤ n`, `Matrix.SpecialLinearGroup (Fin n) ℤ` contains an explicit element
`(E₀₁ E₁₀⁻¹ E₀₁)` of finite order `4`, hence is not torsion-free. -/
theorem exists_orderOf_eq_four_int {n : ℕ} (hn : 2 ≤ n) :
    ∃ g : SpecialLinearGroup (Fin n) ℤ, orderOf g = 4 := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := by simp [i₀, i₁]
  let w : SpecialLinearGroup (Fin n) ℤ :=
    transvection hij (1 : ℤ) * (transvection hij.symm (1 : ℤ))⁻¹ * transvection hij (1 : ℤ)
  have hw2_smul : ∀ v : Fin n → ℤ,
      (w ^ 2) • v = fun k ↦ if k = i₀ ∨ k = i₁ then -v k else v k := fun v ↦ by
    rw [sq, mul_smul, weylRot_smul hij (w • v), weylRot_smul hij v]; funext k
    by_cases hki₀ : k = i₀
    · subst hki₀; simp [hij.symm]
    · by_cases hki₁ : k = i₁
      · subst hki₁; simp [hij.symm]
      · simp [hki₀, hki₁]
  have hw2_ne : w ^ 2 ≠ 1 := fun h1 ↦ by
    have hpt := congrFun (hw2_smul (fun _ ↦ 1)) i₀; rw [h1, one_smul] at hpt; simp at hpt
  have hw4_eq : w ^ 4 = 1 := eq_one_of_forall_smul_eq fun v ↦ by
    rw [(by rfl : (4 : ℕ) = 2 + 2), pow_add, mul_smul, hw2_smul, hw2_smul]; funext k
    by_cases hk : k = i₀ ∨ k = i₁ <;> simp [hk]
  have hdvd : orderOf w ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hw4_eq
  have hndvd : ¬ orderOf w ∣ 2 := mt orderOf_dvd_iff_pow_eq_one.mp hw2_ne
  have hpos : 0 < orderOf w := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf w ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hne1 : orderOf w ≠ 1 := fun h ↦ hndvd (h ▸ one_dvd 2)
  have hne2 : orderOf w ≠ 2 := fun h ↦ hndvd (h ▸ dvd_rfl)
  have hne3 : orderOf w ≠ 3 := fun h ↦ absurd (h ▸ hdvd) (by decide)
  exact ⟨w, by omega⟩

/-- For `2 ≤ n`, `Matrix.SpecialLinearGroup (Fin n) ℤ` is not multiplicatively torsion-free. -/
theorem not_isMulTorsionFree_int {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsMulTorsionFree (SpecialLinearGroup (Fin n) ℤ) := fun htf ↦ by
  obtain ⟨g, hg⟩ := exists_orderOf_eq_four_int hn
  have h1 : g = 1 := @IsMulTorsionFree.eq_of_pow_eq_pow_of_commute _ _ htf 4 (by decide) g 1
    (Commute.one_right g) (by rw [one_pow, ← hg, pow_orderOf_eq_one])
  subst h1; simp at hg

private lemma subsingleton_int_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Subsingleton (SpecialLinearGroup (Fin n) ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨fun _ _ ↦ Subtype.ext (Matrix.ext fun i ↦ i.elim0)⟩
  · have hn1 : n = 1 := by omega
    subst hn1; refine ⟨fun g h ↦ Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
    rw [Fin.eq_zero i, Fin.eq_zero j]; change g.val 0 0 = h.val 0 0
    rw [← Matrix.det_fin_one g.val, ← Matrix.det_fin_one h.val, g.property, h.property]
end PingPongAndTorsion
end Matrix.SpecialLinearGroup

namespace Group

/-- **Exponential word-growth dichotomy for `SL_n(ℤ)`**: `Matrix.SpecialLinearGroup (Fin n) ℤ` has
exponential word growth if and only if `2 ≤ n`. -/
theorem hasExponentialGrowth_specialLinearGroup_int_iff {n : ℕ} :
    HasExponentialGrowth (Matrix.SpecialLinearGroup (Fin n) ℤ) ↔ 2 ≤ n := by
  refine ⟨fun hexp ↦ ?_, fun hn ↦ HasExponentialGrowth.of_isFreeSubsemigroupPair
    (Matrix.SpecialLinearGroup.isFreeSubsemigroupPair_transvection_fin hn)⟩
  by_contra! hlt
  have := Matrix.SpecialLinearGroup.subsingleton_int_of_le_one (by omega : n ≤ 1)
  exact HasPolynomialGrowth.not_hasExponentialGrowth hexp

/-- **Polynomial word-growth dichotomy for `SL_n(ℤ)`**: `Matrix.SpecialLinearGroup (Fin n) ℤ` has
polynomial word growth if and only if `n ≤ 1`. -/
theorem hasPolynomialGrowth_specialLinearGroup_int_iff {n : ℕ} :
    HasPolynomialGrowth (Matrix.SpecialLinearGroup (Fin n) ℤ) ↔ n ≤ 1 := by
  refine ⟨fun hpoly ↦ ?_, fun hn ↦ ?_⟩
  · by_contra! hgt
    exact @HasPolynomialGrowth.not_hasExponentialGrowth _ _ hpoly
      (hasExponentialGrowth_specialLinearGroup_int_iff.mpr (by omega))
  · have := Matrix.SpecialLinearGroup.subsingleton_int_of_le_one hn; infer_instance
end Group

/-! ### 3. Spherical Enumeration, Rational Growth Series, and Growth Rate of `FreeGroup α` -/

namespace FreeGroup

section SphericalAndSeries
/-- Standard finite generating finset `{of a | a : α}` of `FreeGroup α` over `[Fintype α]`,
constructed via `Finset.univ.map` without requiring `[DecidableEq α]`. -/
def stdGenFinset (α : Type*) [Fintype α] : Finset (FreeGroup α) :=
  Finset.univ.map ⟨FreeGroup.of, FreeGroup.of_injective⟩

/-- Definitional unfolding of `FreeGroup.stdGenFinset`. -/
theorem stdGenFinset_def (α : Type*) [Fintype α] :
    stdGenFinset α = Finset.univ.map ⟨FreeGroup.of, FreeGroup.of_injective⟩ := by rfl

@[simp, grind =] theorem mem_stdGenFinset_iff {α : Type*} [Fintype α] {x : FreeGroup α} :
    x ∈ stdGenFinset α ↔ ∃ a : α, FreeGroup.of a = x := by simp [stdGenFinset_def]

@[simp] theorem coe_stdGenFinset (α : Type*) [Fintype α] :
    ((stdGenFinset α : Finset (FreeGroup α)) : Set (FreeGroup α)) = Set.range FreeGroup.of := by
  ext x; simp

@[simp] theorem card_stdGenFinset (α : Type*) [Fintype α] :
    (stdGenFinset α).card = Fintype.card α := by simp [stdGenFinset_def]

/-- The standard finite generating finset `FreeGroup.stdGenFinset α` generates `FreeGroup α`. -/
theorem closure_stdGenFinset_eq_top (α : Type*) [Fintype α] :
    Subgroup.closure (stdGenFinset α : Set (FreeGroup α)) = ⊤ := by
  simpa only [coe_stdGenFinset, basisGenerators_val] using (basisGenerators α).closure_eq_top

/-- Word length on `FreeGroup α` with respect to `Set.range FreeGroup.of` equals the length of
the unique reduced word `x.toWord`. -/
@[simp, grind =]
theorem wordLength_range_of {α : Type*} [DecidableEq α] (x : FreeGroup α) :
    Group.wordLength (Set.range (FreeGroup.of : α → FreeGroup α)) x = x.toWord.length := by
  rw [← basisGenerators_val, ← Group.Generators.wordLength_eq_groupWordLength]
  exact wordLength_basisGenerators x

/-- Word length on `FreeGroup α` with respect to `FreeGroup.stdGenFinset α` equals the length of
the unique reduced word `x.toWord`. -/
theorem wordLength_stdGenFinset {α : Type*} [Fintype α] [DecidableEq α] (x : FreeGroup α) :
    Group.wordLength (stdGenFinset α : Set (FreeGroup α)) x = x.toWord.length := by
  rw [coe_stdGenFinset, wordLength_range_of]

private lemma sphericalGrowth_stdGenFinset_one {α : Type*} [Fintype α] :
    Group.sphericalGrowth (stdGenFinset α) 1 = 2 * Fintype.card α := by
  classical
  have hinj : Function.Injective (fun p : α × Bool ↦ mk [p]) := fun _ _ h ↦ by
    simpa [toWord_mk, reduce_singleton] using congrArg toWord h
  have hset : Group.wordSphereFinset (stdGenFinset α) 1 =
      Finset.univ.image (fun p : α × Bool ↦ mk [p]) := by
    ext x; simp only [Group.mem_wordSphereFinset_iff, closure_stdGenFinset_eq_top,
      Subgroup.mem_top, true_and, wordLength_stdGenFinset, Finset.mem_image, Finset.mem_univ]
    refine ⟨fun hlen ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ by simp [toWord_mk]⟩
    cases hw : x.toWord with
    | nil => simp [hw] at hlen
    | cons p tl =>
      have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa [hw] using hlen)
      subst htl; exact ⟨p, by rw [← hw, mk_toWord]⟩
  rw [← Group.card_wordSphereFinset, hset, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

private lemma sphericalGrowth_stdGenFinset_step {α : Type*} [Fintype α]
    (hα : 1 ≤ Fintype.card α) (n : ℕ) :
    Group.sphericalGrowth (stdGenFinset α) (n + 2) =
      (2 * Fintype.card α - 1) * Group.sphericalGrowth (stdGenFinset α) (n + 1) := by
  classical
  let S := stdGenFinset α
  have hmem_iff : ∀ (m : ℕ) (x : FreeGroup α),
      x ∈ Group.wordSphereFinset S m ↔ x.toWord.length = m := fun m x ↦ by
    rw [Group.mem_wordSphereFinset_iff, closure_stdGenFinset_eq_top, wordLength_stdGenFinset]; simp
  let forbid : FreeGroup α → α × Bool := fun x ↦ match x.toWord with
    | [] => (Classical.choice (Fintype.card_pos_iff.mp hα), true)
    | q :: _ => (q.1, !q.2)
  let extSet : FreeGroup α → Finset (FreeGroup α) := fun x ↦
    (Finset.univ.erase (forbid x)).image (fun p ↦ mk [p] * x)
  have htoWord_ext : ∀ {x : FreeGroup α}, x ∈ Group.wordSphereFinset S (n + 1) →
      ∀ {p : α × Bool}, p ∈ Finset.univ.erase (forbid x) →
        (mk [p] * x).toWord = p :: x.toWord := fun {x} hx {p} hp ↦ by
    have hlen : x.toWord.length = n + 1 := (hmem_iff (n + 1) x).mp hx
    have hne : p ≠ forbid x := (Finset.mem_erase.mp hp).1
    have hhead : x.toWord.head? ≠ some (p.1, !p.2) := by
      cases hw : x.toWord with
      | nil => simp [hw] at hlen
      | cons q tl =>
        have hforb : forbid x = (q.1, !q.2) := by simp [forbid, hw]
        rw [List.head?_cons, ne_eq, Option.some.injEq]; rintro hqp; apply hne
        rw [hforb, Prod.ext_iff]
        exact ⟨(congrArg Prod.fst hqp).symm, by
          have hb := congrArg Prod.snd hqp; dsimp at hb; rw [hb, Bool.not_not]⟩
    simpa [ite_eq_right hhead] using toWord_mk_mul_eq p.1 p.2 x
  have hbiUnion : Group.wordSphereFinset S (n + 2) =
      (Group.wordSphereFinset S (n + 1)).biUnion extSet := by
    ext y; simp only [Finset.mem_biUnion, extSet, Finset.mem_image]
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx, p, hp, hpy⟩ ↦
      hpy ▸ (hmem_iff _ _).mpr (by rw [htoWord_ext hx hp, List.length_cons, (hmem_iff _ _).mp hx])⟩
    have hylen : y.toWord.length = n + 2 := (hmem_iff (n + 2) y).mp hy
    rcases hwy : y.toWord with _ | ⟨p, _ | ⟨q, tl⟩⟩
    · simp [hwy] at hylen
    · simp [hwy] at hylen
    · have htl_len : tl.length = n := by
        rw [hwy, List.length_cons, List.length_cons] at hylen; omega
      let x : FreeGroup α := mk [(p.1, !p.2)] * y
      have hx_word : x.toWord = q :: tl := by
        have hhead : y.toWord.head? = some (p.1, !(!p.2)) := by simp [hwy]
        have hmul := toWord_mk_mul_eq p.1 (!p.2) y
        rwa [ite_eq_left hhead, hwy] at hmul
      have hx_mem : x ∈ Group.wordSphereFinset S (n + 1) := by
        rw [hmem_iff, hx_word, List.length_cons, htl_len]
      have hpx : mk [p] * x = y := by
        have hinv : mk [(p.1, !p.2)] = (mk [p])⁻¹ := by rw [inv_mk]; cases p; rfl
        dsimp [x]; rw [hinv, mul_inv_cancel_left]
      have hp_forb : p ≠ forbid x := fun hp_eq ↦ by
        have hforb : forbid x = (q.1, !q.2) := by simp [forbid, hx_word]
        rw [hforb] at hp_eq
        have hhead_x : x.toWord.head? = some (p.1, !p.2) := by
          rw [hx_word, hp_eq, List.head?_cons]; simp
        have hmul := toWord_mk_mul_eq p.1 p.2 x
        rw [hpx, ite_eq_left hhead_x, hx_word] at hmul
        have hlen_bad := congrArg List.length hmul
        rw [hylen, List.length_tail, List.length_cons, htl_len] at hlen_bad; omega
      exact ⟨x, hx_mem, p, Finset.mem_erase.mpr ⟨hp_forb, Finset.mem_univ p⟩, hpx⟩
  have hdisj : Set.PairwiseDisjoint (Group.wordSphereFinset S (n + 1) : Set (FreeGroup α))
      extSet := fun x₁ hx₁ x₂ hx₂ hne ↦ Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦ by
    obtain ⟨p₁, hp₁, heq₁⟩ := Finset.mem_image.mp hy₁
    obtain ⟨p₂, hp₂, heq₂⟩ := Finset.mem_image.mp hy₂
    have hw : p₁ :: x₁.toWord = p₂ :: x₂.toWord := by
      rw [← htoWord_ext hx₁ hp₁, heq₁, ← heq₂, htoWord_ext hx₂ hp₂]
    exact hne (toWord_injective (List.cons.inj hw).2)
  have hcard_ext : ∀ x ∈ Group.wordSphereFinset S (n + 1),
      (extSet x).card = 2 * Fintype.card α - 1 := fun x _ ↦ by
    have hinj : Function.Injective (fun p : α × Bool ↦ mk [p] * x) := fun _ _ h ↦ by
      simpa [toWord_mk, reduce_singleton] using congrArg toWord (mul_right_cancel h)
    dsimp [extSet]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
  rw [← Group.card_wordSphereFinset, ← Group.card_wordSphereFinset, hbiUnion,
    Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_ext, Finset.sum_const, smul_eq_mul,
    mul_comm]

/-- **Spherical enumeration of `FreeGroup α`**: for `1 ≤ Fintype.card α` and every `n : ℕ`,
`sphericalGrowth (stdGenFinset α) (n + 1) = 2 * |α| * (2 * |α| - 1) ^ n`. -/
theorem sphericalGrowth_stdGenFinset_succ {α : Type*} [Fintype α] (hα : 1 ≤ Fintype.card α)
    (n : ℕ) : Group.sphericalGrowth (stdGenFinset α) (n + 1) =
      2 * Fintype.card α * (2 * Fintype.card α - 1) ^ n := by
  induction n with
  | zero => simp [sphericalGrowth_stdGenFinset_one]
  | succ n ih => rw [sphericalGrowth_stdGenFinset_step hα n, ih, pow_succ]; ring

/-- **Rational spherical growth series of `FreeGroup α`** in `PowerSeries ℤ`:
`(1 - (2 |α| - 1) X) Σ_{S_α}(X) = 1 + X` for `1 ≤ Fintype.card α`. -/
theorem one_sub_mul_sphericalGrowthSeries_stdGenFinset {α : Type*} [Fintype α]
    (hα : 1 ≤ Fintype.card α) :
    (1 - ((2 * (Fintype.card α : ℤ) - 1 : ℤ) • PowerSeries.X)) *
        Group.sphericalGrowthSeries (stdGenFinset α) = 1 + PowerSeries.X := by
  let r : ℕ := Fintype.card α
  have hr : 1 ≤ 2 * r := by omega
  ext (_ | _ | m)
  · rw [sub_mul, one_mul, map_sub, smul_mul_assoc, map_zsmul, PowerSeries.coeff_zero_X_mul,
      smul_zero, sub_zero, Group.coeff_sphericalGrowthSeries, Group.sphericalGrowth_zero,
      map_add, PowerSeries.coeff_zero_one, PowerSeries.coeff_zero_X, add_zero, Nat.cast_one]
  · rw [sub_mul, one_mul, map_sub, smul_mul_assoc, map_zsmul, PowerSeries.coeff_succ_X_mul,
      Group.coeff_sphericalGrowthSeries, Group.coeff_sphericalGrowthSeries,
      Group.sphericalGrowth_zero, sphericalGrowth_stdGenFinset_one,
      map_add, PowerSeries.coeff_one_X, show PowerSeries.coeff 1 (1 : PowerSeries ℤ) = 0 by simp,
      zero_add, zsmul_eq_mul]
    push_cast; ring
  · rw [sub_mul, one_mul, map_sub, smul_mul_assoc, map_zsmul, PowerSeries.coeff_succ_X_mul,
      Group.coeff_sphericalGrowthSeries, Group.coeff_sphericalGrowthSeries,
      sphericalGrowth_stdGenFinset_step hα m, zsmul_eq_mul, map_add,
      show PowerSeries.coeff (m + 2) (1 : PowerSeries ℤ) = 0 by simp,
      show PowerSeries.coeff (m + 2) (PowerSeries.X : PowerSeries ℤ) = 0 by
        rw [PowerSeries.coeff_X, ite_eq_right (by omega)],
      add_zero]
    change (((2 * r - 1) * Group.sphericalGrowth (stdGenFinset α) (m + 1) : ℕ) : ℤ) -
      (2 * (r : ℤ) - 1) * (Group.sphericalGrowth (stdGenFinset α) (m + 1) : ℤ) = 0
    rw [Nat.cast_mul, Nat.cast_sub hr]; push_cast; ring

/-- **Rational cumulative ball growth series of `FreeGroup α`** in `PowerSeries ℤ`:
`(1 - X) (1 - (2 |α| - 1) X) B_{S_α}(X) = 1 + X` for `1 ≤ Fintype.card α`. -/
theorem one_sub_X_mul_one_sub_mul_ballGrowthSeries_stdGenFinset {α : Type*} [Fintype α]
    (hα : 1 ≤ Fintype.card α) :
    (1 - PowerSeries.X) * (1 - ((2 * (Fintype.card α : ℤ) - 1 : ℤ) • PowerSeries.X)) *
        Group.ballGrowthSeries (stdGenFinset α) = 1 + PowerSeries.X := by
  rw [mul_comm (1 - PowerSeries.X), mul_assoc, Group.one_sub_X_mul_ballGrowthSeries,
    one_sub_mul_sphericalGrowthSeries_stdGenFinset hα]

private lemma two_mul_sum_geom_lt {q : ℕ} (hq : 3 ≤ q) :
    ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, q ^ k < q ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, Nat.mul_add, pow_succ]
    have ih := two_mul_sum_geom_lt hq n
    have hq_pos : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
    nlinarith

private lemma growthLe_wordGrowth_stdGenFinset_of_card_eq_one {α : Type*} [Fintype α]
    (h1 : Fintype.card α = 1) :
    Group.GrowthLe (Group.wordGrowth (stdGenFinset α)) (fun n ↦ n ^ 1) := by
  have hα : 1 ≤ Fintype.card α := by omega
  have heq : ∀ n : ℕ, Group.wordGrowth (stdGenFinset α) n = 2 * n + 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Group.wordGrowth_succ, ih, sphericalGrowth_stdGenFinset_succ hα n, h1]; ring
  exact Group.growthLe_iff.mpr ⟨3, by decide, fun n hn ↦ by rw [heq n, pow_one]; omega⟩

/-- **Fekete exponential growth rate of `FreeGroup α`**: for `1 ≤ Fintype.card α`,
`Group.growthRate (FreeGroup.stdGenFinset α) = 2 * |α| - 1`. -/
theorem growthRate_stdGenFinset {α : Type*} [Fintype α] (hα : 1 ≤ Fintype.card α) :
    Group.growthRate (stdGenFinset α) = 2 * (Fintype.card α : ℝ) - 1 := by
  let S := stdGenFinset α; let r : ℕ := Fintype.card α
  rcases eq_or_lt_of_le hα with hr1 | hr2
  · rw [Group.growthRate_eq_one_of_growthLe_pow
        (growthLe_wordGrowth_stdGenFinset_of_card_eq_one hr1.symm), ← hr1]; norm_num
  · let q : ℕ := 2 * r - 1
    have hq3 : 3 ≤ q := by omega
    have hq_cast : (q : ℝ) = 2 * (r : ℝ) - 1 := by
      dsimp [q]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; rfl
    rw [← hq_cast]; apply le_antisymm
    · have hub : ∀ n : ℕ, Group.wordGrowth S n ≤ (r + 1) * q ^ n := fun n ↦ by
        have hsum_eq : Group.wordGrowth S n = 1 + 2 * r * ∑ k ∈ Finset.range n, q ^ k := by
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Group.wordGrowth_succ, ih, sphericalGrowth_stdGenFinset_succ hα m,
              Finset.sum_range_succ]; dsimp [r, q]; ring
        have hgeom := two_mul_sum_geom_lt hq3 n
        have hqn1 : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
        rw [hsum_eq]; nlinarith
      have htend_rhs : Tendsto (fun n : ℕ ↦ ((r + 1 : ℝ) ^ (n : ℝ)⁻¹) * (q : ℝ))
          atTop (𝓝 (q : ℝ)) := by
        have hcont : Tendsto (fun x : ℝ ↦ (r + 1 : ℝ) ^ x) (𝓝 0) (𝓝 1) := by
          simpa using (Real.continuousAt_const_rpow (a := (r + 1 : ℝ)) (b := 0)
            (by positivity)).tendsto
        simpa using (hcont.comp tendsto_inv_atTop_nhds_zero_nat).mul_const (q : ℝ)
      refine le_of_tendsto_of_tendsto (Group.tendsto_wordGrowth_rpow_inv S) htend_rhs ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      calc (Group.wordGrowth S n : ℝ) ^ (n : ℝ)⁻¹
          ≤ (((r + 1) * q ^ n : ℕ) : ℝ) ^ (n : ℝ)⁻¹ :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hub n) (by positivity)
        _ = ((r + 1 : ℝ) ^ (n : ℝ)⁻¹) * (q : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast (q : ℝ) n, ← Real.rpow_mul (by positivity),
              mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    · refine ge_of_tendsto (Group.tendsto_wordGrowth_rpow_inv S) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hlow : q ^ (m + 1) ≤ Group.wordGrowth S (m + 1) := calc
        q ^ (m + 1) = q * q ^ m := pow_succ' q m
        _ ≤ (2 * r) * q ^ m := Nat.mul_le_mul_right _ (by omega)
        _ = Group.sphericalGrowth S (m + 1) := (sphericalGrowth_stdGenFinset_succ hα m).symm
        _ ≤ Group.wordGrowth S (m + 1) := Group.sphericalGrowth_le_wordGrowth S (m + 1)
      calc (q : ℝ) = ((q ^ (m + 1) : ℕ) : ℝ) ^ ((m + 1 : ℕ) : ℝ)⁻¹ := by
            rw [Nat.cast_pow, ← Real.rpow_natCast (q : ℝ) (m + 1),
              ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
        _ ≤ (Group.wordGrowth S (m + 1) : ℝ) ^ ((m + 1 : ℕ) : ℝ)⁻¹ :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlow) (by positivity)
end SphericalAndSeries
end FreeGroup

namespace Group

/-- **Exponential word-growth dichotomy for finite-rank free groups**: for `[Finite α]`,
`FreeGroup α` has exponential word growth if and only if `2 ≤ Nat.card α`. -/
theorem hasExponentialGrowth_freeGroup_iff {α : Type*} [Finite α] :
    HasExponentialGrowth (FreeGroup α) ↔ 2 ≤ Nat.card α := by
  let _ : Fintype α := Fintype.ofFinite α; rw [Nat.card_eq_fintype_card]
  refine ⟨fun hexp ↦ ?_, fun hcard ↦ ?_⟩
  · by_contra! hlt
    rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
    · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
      exact HasPolynomialGrowth.not_hasExponentialGrowth hexp
    · have hpoly : HasPolynomialGrowth (FreeGroup α) :=
        hasPolynomialGrowth_iff_exists.mpr ⟨FreeGroup.stdGenFinset α,
          FreeGroup.closure_stdGenFinset_eq_top α, 1,
          FreeGroup.growthLe_wordGrowth_stdGenFinset_of_card_eq_one (by omega)⟩
      exact @HasPolynomialGrowth.not_hasExponentialGrowth _ _ hpoly hexp
  · have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega); infer_instance

/-- **Polynomial word-growth dichotomy for finite-rank free groups**: for `[Finite α]`,
`FreeGroup α` has polynomial word growth if and only if `Nat.card α ≤ 1`. -/
theorem hasPolynomialGrowth_freeGroup_iff {α : Type*} [Finite α] :
    HasPolynomialGrowth (FreeGroup α) ↔ Nat.card α ≤ 1 := by
  refine ⟨fun hpoly ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hgt
    exact @HasPolynomialGrowth.not_hasExponentialGrowth _ _ hpoly
      (hasExponentialGrowth_freeGroup_iff.mpr (by omega))
  · let _ : Fintype α := Fintype.ofFinite α; rw [Nat.card_eq_fintype_card] at hle
    rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
    · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0; infer_instance
    · exact hasPolynomialGrowth_iff_exists.mpr ⟨FreeGroup.stdGenFinset α,
        FreeGroup.closure_stdGenFinset_eq_top α, 1,
        FreeGroup.growthLe_wordGrowth_stdGenFinset_of_card_eq_one (by omega)⟩
end Group

/-! ### 4. Restricted Wreath Products `A ≀ ℤ` and the Lamplighter Group -/

namespace RestrictedBase

/-- Over an infinite index set `I` with nontrivial base group `A`, the restricted direct product
`RestrictedBase A I` is not finitely generated. -/
theorem not_fg {A I : Type*} [Group A] [Nontrivial A] [Infinite I] :
    ¬ Group.FG (RestrictedBase A I) := by
  intro hFG
  obtain ⟨S, hS_top, hS_fin⟩ := Group.fg_iff.mp hFG
  let U : Set I := ⋃ f ∈ S, (f.support : Set I)
  have hU_fin : U.Finite := hS_fin.biUnion fun f _ ↦ f.support.finite_toSet
  let H : Subgroup (RestrictedBase A I) :=
    { carrier := {f | (f.support : Set I) ⊆ U}
      one_mem' := by simp [U]
      mul_mem' := fun {f₁ f₂} hf₁ hf₂ i hi ↦ by
        rw [Finset.mem_coe, mem_support_iff, Subgroup.coe_mul, Pi.mul_apply] at hi
        by_contra hnot
        have h₁ : (f₁ : I → A) i = 1 := by
          by_contra h1; exact hnot (hf₁ (Finset.mem_coe.mpr (mem_support_iff.mpr h1)))
        have h₂ : (f₂ : I → A) i = 1 := by
          by_contra h2; exact hnot (hf₂ (Finset.mem_coe.mpr (mem_support_iff.mpr h2)))
        exact hi (by rw [h₁, h₂, mul_one])
      inv_mem' := fun {f} hf ↦ by change (f⁻¹.support : Set I) ⊆ U; rwa [support_inv] }
  have hle : Subgroup.closure S ≤ H :=
    (Subgroup.closure_le H).mpr fun _ hf _ hi ↦ Set.mem_biUnion hf hi
  rw [hS_top] at hle
  obtain ⟨i₀, hi₀⟩ := hU_fin.exists_notMem; obtain ⟨a₀, ha₀⟩ := exists_ne (1 : A)
  exact hi₀ (hle (Subgroup.mem_top (single i₀ a₀)) (by rw [support_single_of_ne ha₀]; simp))
end RestrictedBase

namespace RestrictedWreathProduct

open scoped commutatorElement

/-- Over an infinite index set `I` with nontrivial base group `A`, `RestrictedWreathProduct A Γ I`
is never polycyclic because its normal base subgroup `RestrictedBase A I` is not finitely
generated. -/
theorem not_isPolycyclic {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]
    [Nontrivial A] [Infinite I] : ¬ Group.IsPolycyclic (RestrictedWreathProduct A Γ I) := by
  intro _
  let B : Subgroup (RestrictedWreathProduct A Γ I) :=
    (SemidirectProduct.inl : RestrictedBase A I →* RestrictedWreathProduct A Γ I).range
  let e : RestrictedBase A I ≃* B := MonoidHom.ofInjective SemidirectProduct.inl_injective
  exact RestrictedBase.not_fg (Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective)

/-- When both `A` and `Γ` are commutative groups, `RestrictedWreathProduct A Γ I` is metabelian
(`Subgroup.derivedSeries _ 2 = ⊥`). -/
theorem derivedSeries_two_eq_bot_of_isMulCommutative {A Γ I : Type*} [Group A] [Group Γ]
    [MulAction Γ I] [IsMulCommutative A] [IsMulCommutative Γ] :
    Subgroup.derivedSeries (RestrictedWreathProduct A Γ I) 2 = ⊥ := by
  let W := RestrictedWreathProduct A Γ I
  let B : Subgroup W := (SemidirectProduct.inl : RestrictedBase A I →* W).range
  have hcomm_B : ∀ x ∈ B, ∀ y ∈ B, Commute x y := by
    rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩; rw [commute_iff_eq, ← map_mul, ← map_mul]
    exact congrArg SemidirectProduct.inl (RestrictedBase.ext fun _ ↦ mul_comm' _ _)
  have hder1 : Subgroup.derivedSeries W 1 ≤ B := by
    rw [Subgroup.derivedSeries_one, commutator_eq_closure]
    refine (Subgroup.closure_le B).mpr fun _ ⟨u, v, huv⟩ ↦ huv ▸ ⟨⁅u, v⁆.left,
      SemidirectProduct.ext rfl ((by
        change (SemidirectProduct.rightHom : W →* Γ) ⁅u, v⁆ = 1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact mul_comm' _ _ : (⁅u, v⁆ : W).right = 1).symm)⟩
  rw [eq_bot_iff, Subgroup.derivedSeries_succ, Subgroup.commutator_le]
  intro x hx y hy; rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact hcomm_B x (hder1 hx) y (hder1 hy)

/-- When both `A` and `Γ` are commutative groups, `RestrictedWreathProduct A Γ I` is solvable. -/
instance instIsSolvableOfIsMulCommutative {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]
    [IsMulCommutative A] [IsMulCommutative Γ] :
    Group.IsSolvable (RestrictedWreathProduct A Γ I) :=
  ⟨⟨2, derivedSeries_two_eq_bot_of_isMulCommutative⟩⟩
end RestrictedWreathProduct

namespace StandardRestrictedWreathProduct

section GrowthAndFG
/-- Whenever `A` and `Γ` are finitely generated groups, their standard restricted wreath product
`StandardRestrictedWreathProduct A Γ` is finitely generated. -/
instance instFG {A Γ : Type*} [Group A] [Group Γ] [Group.FG A] [Group.FG Γ] :
    Group.FG (StandardRestrictedWreathProduct A Γ) := by
  obtain ⟨S_A, hS_A, hfin_A⟩ := Group.fg_iff.mp ‹Group.FG A›
  obtain ⟨S_Γ, hS_Γ, hfin_Γ⟩ := Group.fg_iff.mp ‹Group.FG Γ›
  let U : Set (StandardRestrictedWreathProduct A Γ) :=
    RestrictedWreathProduct.single (1 : Γ) '' S_A ∪ SemidirectProduct.inr '' S_Γ
  refine Group.fg_iff.mpr ⟨U, eq_top_iff.mpr fun w _ ↦ ?_, (hfin_A.image _).union (hfin_Γ.image _)⟩
  let H := Subgroup.closure U
  have hinr : ∀ γ : Γ, SemidirectProduct.inr γ ∈ H := fun γ ↦ by
    have hle : Subgroup.closure S_Γ ≤ H.comap SemidirectProduct.inr :=
      (Subgroup.closure_le _).mpr fun x hx ↦ Subgroup.subset_closure (Or.inr ⟨x, hx, rfl⟩)
    rw [hS_Γ] at hle; exact hle (Subgroup.mem_top γ)
  have hsingle1 : ∀ a : A, RestrictedWreathProduct.single (1 : Γ) a ∈ H := fun a ↦ by
    have hle : Subgroup.closure S_A ≤ H.comap (RestrictedWreathProduct.single (1 : Γ)) :=
      (Subgroup.closure_le _).mpr fun x hx ↦ Subgroup.subset_closure (Or.inl ⟨x, hx, rfl⟩)
    rw [hS_A] at hle; exact hle (Subgroup.mem_top a)
  have hsingle : ∀ (γ : Γ) (a : A), RestrictedWreathProduct.single γ a ∈ H := fun γ a ↦ by
    have hconj := RestrictedWreathProduct.inr_conj_single (A := A) (Γ := Γ) (I := Γ) γ 1 a
    rw [smul_eq_mul, mul_one] at hconj; rw [← hconj]
    exact H.mul_mem (H.mul_mem (hinr γ) (hsingle1 a)) (H.inv_mem (hinr γ))
  have hinl : ∀ f : RestrictedBase A Γ, SemidirectProduct.inl f ∈ H := fun f ↦ by
    have hle : (⨆ γ : Γ, (RestrictedBase.single γ : A →* RestrictedBase A Γ).range) ≤
        H.comap SemidirectProduct.inl := iSup_le fun γ _ ⟨a, ha⟩ ↦ by
      rw [← ha, Subgroup.mem_comap, ← MonoidHom.comp_apply, ← RestrictedWreathProduct.single_def]
      exact hsingle γ a
    rw [RestrictedBase.iSup_range_single] at hle; exact hle (Subgroup.mem_top f)
  rw [← SemidirectProduct.inl_left_mul_inr_right w]; exact H.mul_mem (hinl w.left) (hinr w.right)

private abbrev shiftElem (A : Type*) [Group A] :
    StandardRestrictedWreathProduct A (Multiplicative ℤ) :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))

private noncomputable abbrev lampShiftElem {A : Type*} [Group A] (a : A) :
    StandardRestrictedWreathProduct A (Multiplicative ℤ) :=
  RestrictedWreathProduct.single (1 : Multiplicative ℤ) a * shiftElem A

private lemma shift_mul_left_eq_prev {A : Type*} [Group A]
    (w : StandardRestrictedWreathProduct A (Multiplicative ℤ)) (m : ℤ) :
    ((shiftElem A * w).left : Multiplicative ℤ → A) (Multiplicative.ofAdd m) =
      (w.left : Multiplicative ℤ → A) (Multiplicative.ofAdd (-1 + m)) := by
  rw [RestrictedWreathProduct.mul_left_apply]
  change (1 : A) * (w.left : Multiplicative ℤ → A)
    ((Multiplicative.ofAdd (1 : ℤ))⁻¹ * Multiplicative.ofAdd m) = _
  rw [one_mul, ← ofAdd_neg, ← ofAdd_add]

private lemma boolWordEval_left_neg_eq_one {A : Type*} [Group A] (a : A) :
    ∀ (w : List Bool) (m : ℤ), m < 0 →
      ((Monoid.boolWordEval (lampShiftElem a) (shiftElem A) w).left :
        Multiplicative ℤ → A) (Multiplicative.ofAdd m) = 1
  | [], _, _ => rfl
  | bit :: u, m, hm => by
    let δa : StandardRestrictedWreathProduct A (Multiplicative ℤ) :=
      RestrictedWreathProduct.single (1 : Multiplicative ℤ) a
    have hshift := (shift_mul_left_eq_prev _ m).trans
      (boolWordEval_left_neg_eq_one a u (-1 + m) (by omega))
    cases bit
    · rw [Monoid.boolWordEval_cons, Bool.cond_false]; exact hshift
    · rw [Monoid.boolWordEval_cons, Bool.cond_true]
      change ((δa * shiftElem A * Monoid.boolWordEval (lampShiftElem a) (shiftElem A) u).left :
        Multiplicative ℤ → A) (Multiplicative.ofAdd m) = 1
      have hne : Multiplicative.ofAdd m ≠ (1 : Multiplicative ℤ) := fun h ↦ by
        have := Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm); omega
      rw [mul_assoc δa, RestrictedWreathProduct.mul_left_apply,
        RestrictedWreathProduct.left_single, RestrictedWreathProduct.right_single, inv_one,
        one_smul, RestrictedBase.single_apply_of_ne hne, one_mul, hshift]

private lemma boolWordEval_cons_left_zero {A : Type*} [Group A] (a : A) (bit : Bool)
    (u : List Bool) :
    ((Monoid.boolWordEval (lampShiftElem a) (shiftElem A) (bit :: u)).left :
      Multiplicative ℤ → A) (1 : Multiplicative ℤ) = cond bit a 1 := by
  let δa : StandardRestrictedWreathProduct A (Multiplicative ℤ) :=
    RestrictedWreathProduct.single (1 : Multiplicative ℤ) a
  have hshift : ((shiftElem A * Monoid.boolWordEval (lampShiftElem a) (shiftElem A) u).left :
      Multiplicative ℤ → A) (Multiplicative.ofAdd 0) = 1 :=
    (shift_mul_left_eq_prev _ 0).trans (boolWordEval_left_neg_eq_one a u (-1 + 0) (by omega))
  cases bit
  · rw [Monoid.boolWordEval_cons, Bool.cond_false, Bool.cond_false]; exact hshift
  · rw [Monoid.boolWordEval_cons, Bool.cond_true, Bool.cond_true]
    change ((δa * shiftElem A * Monoid.boolWordEval (lampShiftElem a) (shiftElem A) u).left :
      Multiplicative ℤ → A) (1 : Multiplicative ℤ) = a
    rw [mul_assoc δa, RestrictedWreathProduct.mul_left_apply, RestrictedWreathProduct.left_single,
      RestrictedWreathProduct.right_single, inv_one, one_smul, RestrictedBase.single_apply_self,
      show (1 : Multiplicative ℤ) = Multiplicative.ofAdd 0 from rfl, hshift, mul_one]

private lemma toAdd_right_boolWordEval {A : Type*} [Group A] (a : A) :
    ∀ w : List Bool,
      Multiplicative.toAdd ((Monoid.boolWordEval (lampShiftElem a) (shiftElem A) w).right) =
        (w.length : ℤ)
  | [] => rfl
  | bit :: u => by
    rw [Monoid.boolWordEval_cons, SemidirectProduct.mul_right, toAdd_mul,
      toAdd_right_boolWordEval a u, List.length_cons, Nat.cast_add, Nat.cast_one]
    cases bit <;> simp [lampShiftElem, shiftElem, add_comm]

/-- In `StandardRestrictedWreathProduct A (Multiplicative ℤ)`, for `a ≠ 1` in `A`, the
lamp-and-shift `single 1 a * inr (ofAdd 1)` and pure shift `inr (ofAdd 1)` form a free
subsemigroup pair. -/
theorem isFreeSubsemigroupPair_single_mul_shift {A : Type*} [Group A] {a : A} (ha : a ≠ 1) :
    Monoid.IsFreeSubsemigroupPair
      (RestrictedWreathProduct.single (A := A) (Γ := Multiplicative ℤ) (I := Multiplicative ℤ)
        (1 : Multiplicative ℤ) a * SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))) := by
  change Monoid.IsFreeSubsemigroupPair (lampShiftElem a) (shiftElem A)
  intro w₁; induction w₁ with
  | nil =>
    intro w₂ heq
    have hlen : (0 : ℤ) = (w₂.length : ℤ) := (toAdd_right_boolWordEval a []).symm.trans
      ((congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) heq).trans
        (toAdd_right_boolWordEval a w₂))
    exact (List.eq_nil_of_length_eq_zero (Int.ofNat.inj hlen.symm)).symm
  | cons bit₁ u₁ ih =>
    rintro (_ | ⟨bit₂, u₂⟩) heq
    · have hlen : ((bit₁ :: u₁).length : ℤ) = (0 : ℤ) :=
        (toAdd_right_boolWordEval a (bit₁ :: u₁)).symm.trans
          ((congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) heq).trans
            (toAdd_right_boolWordEval a []))
      exact (Nat.succ_ne_zero u₁.length (Int.ofNat.inj hlen)).elim
    · have h0 : cond bit₁ a 1 = cond bit₂ a 1 :=
        (boolWordEval_cons_left_zero a bit₁ u₁).symm.trans
          ((congrFun (congrArg (Subtype.val ∘ SemidirectProduct.left) heq) 1).trans
            (boolWordEval_cons_left_zero a bit₂ u₂))
      have hbit : bit₁ = bit₂ := by
        cases bit₁ <;> cases bit₂
        · rfl
        · exact (ha h0.symm).elim
        · exact (ha h0).elim
        · rfl
      subst hbit; rw [Monoid.boolWordEval_cons, Monoid.boolWordEval_cons] at heq
      exact congrArg (List.cons bit₁) (ih (mul_left_cancel heq))

/-- For every finitely generated nontrivial group `A`, the standard restricted wreath product
`StandardRestrictedWreathProduct A (Multiplicative ℤ)` has exponential word growth. -/
instance instHasExponentialGrowthInt {A : Type*} [Group A] [Group.FG A] [Nontrivial A] :
    Group.HasExponentialGrowth (StandardRestrictedWreathProduct A (Multiplicative ℤ)) :=
  let ⟨_, ha⟩ := exists_ne (1 : A)
  Group.HasExponentialGrowth.of_isFreeSubsemigroupPair (isFreeSubsemigroupPair_single_mul_shift ha)
end GrowthAndFG

section Lamplighter
/-- The lamplighter group `(ℤ/2ℤ) ≀ ℤ` is solvable (metabelian of derived length at most `2`). -/
instance instIsSolvableLamplighter : Group.IsSolvable
    (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) := inferInstance

/-- The lamplighter group `(ℤ/2ℤ) ≀ ℤ` is elementary amenable. -/
theorem isElementaryAmenable_lamplighter : Group.IsElementaryAmenable
    (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :=
  Group.IsElementaryAmenable.of_isSolvable

/-- The lamplighter group `(ℤ/2ℤ) ≀ ℤ` is not polycyclic. -/
theorem not_isPolycyclic_lamplighter : ¬ Group.IsPolycyclic
    (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :=
  RestrictedWreathProduct.not_isPolycyclic

/-- **Lamplighter group growth and structure package**:
`StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)` is finitely
generated, metabelian (`derivedSeries _ 2 = ⊥`), solvable, elementary amenable, not polycyclic,
and has exponential word growth. -/
theorem lamplighter_package :
    let L := StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)
    Group.FG L ∧ Subgroup.derivedSeries L 2 = ⊥ ∧ Group.IsSolvable L ∧
      Group.IsElementaryAmenable L ∧ ¬ Group.IsPolycyclic L ∧ Group.HasExponentialGrowth L :=
  ⟨inferInstance, RestrictedWreathProduct.derivedSeries_two_eq_bot_of_isMulCommutative,
    inferInstance, isElementaryAmenable_lamplighter, not_isPolycyclic_lamplighter, inferInstance⟩
end Lamplighter
end StandardRestrictedWreathProduct

end
