module

public import PaperLib.Optimization.LinearProgramming.ExtremePointSupport
public import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Multiple-Choice Master Linear Programs, Column Generation, and Fractionality Bounds

This module develops Dantzig–Wolfe / multiple-choice master linear programs `(MP)`, finite
restricted master problems `(RMP)`, column-generation pricing optimality and improvement
certificates over arbitrary (possibly infinite or uncountable) column families, extreme-point
optimal attainment, and sharp extreme-point fractionality bounds:

1. **Multiple-choice master LP `(MP)` and pure (`{0, 1}`) policy relaxation**: finitely supported
   master weights `x : ∀ j, K j →₀ ℝ` over arbitrary column types `K : J → Type*`, master objective
   `LinearProgramming.MultipleChoice.masterObj`, linking resource consumption
   `LinearProgramming.MultipleChoice.masterResource`, master feasibility and optimality
   (`LinearProgramming.MultipleChoice.IsMasterFeasible`,
   `LinearProgramming.MultipleChoice.IsMasterOptimal`), pure policy embedding
   `LinearProgramming.MultipleChoice.pureToMaster`, LP relaxation lower bounds
   `LinearProgramming.MultipleChoice.IsMasterOptimal.le_pureMasterObj`, and binary exactness
   (`LinearProgramming.MultipleChoice.exists_pureToMaster_of_isBinaryMasterSol`,
   `LinearProgramming.MultipleChoice.IsMasterOptimal.exists_isPureMasterOptimal`).
2. **Column-generation pricing, weak duality, and `(RMP)` strong duality**: master dual objective
   `LinearProgramming.MultipleChoice.masterDualObj`, reduced cost
   `LinearProgramming.MultipleChoice.reducedCost`, exact master duality-gap identity
   `LinearProgramming.MultipleChoice.masterObj_sub_masterDualObj_eq`, unconditional master weak
   duality `LinearProgramming.MultipleChoice.masterDualObj_le_masterObj` across arbitrary `K j`,
   finite restricted master problems (`LinearProgramming.MultipleChoice.rmpObj`,
   `LinearProgramming.MultipleChoice.rmpResource`,
   `LinearProgramming.MultipleChoice.IsRestrictedMasterFeasible`,
   `LinearProgramming.MultipleChoice.rmpFeasibleSet`,
   `LinearProgramming.MultipleChoice.IsRestrictedMasterOptimal`), `Finsupp` lifting
   `LinearProgramming.MultipleChoice.rmpToMaster` and subset monotonicity
   `LinearProgramming.MultipleChoice.rmpEmbed`, `(RMP)` strong duality via slack reduction
   (`LinearProgramming.MultipleChoice.exists_rmpOptimal_and_dual_of_feasible`,
   `LinearProgramming.MultipleChoice.IsRestrictedMasterOptimal.exists_dual_eq`), the global `(MP)`
   optimality certificate from nonnegative reduced costs
   `LinearProgramming.MultipleChoice.isMasterOptimal_rmpToMaster_of_nonneg_reducedCost`, and
   negative reduced cost necessity
   `LinearProgramming.MultipleChoice.exists_reducedCost_lt_zero_of_lt`.
3. **Compactness, extreme-point attainment, and fractionality bounds**: convexity and compactness
   of `rmpFeasibleSet`, extreme-point optimal attainment
   `LinearProgramming.MultipleChoice.exists_mem_extremePoints_isRestrictedMasterOptimal`,
   fractional blocks `LinearProgramming.MultipleChoice.IsFractionalBlock`, standard-form
   extreme-point lifting, the joint fractional-block plus strict-slack bound
   `LinearProgramming.MultipleChoice.card_fractionalBlocks_add_card_slack_le`, the global
   fractional-block bound `LinearProgramming.MultipleChoice.card_fractionalBlocks_le`
   (`≤ Fintype.card m`), the per-block active-column bound
   `LinearProgramming.MultipleChoice.card_support_block_le` (`≤ Fintype.card m + 1`),
   single-resource specializations (`Fintype.card m ≤ 1` and `[Unique m]`), and nontrivial `Fin 2`
   witnesses.
-/

@[expose] public section

open scoped Matrix

namespace LinearProgramming.MultipleChoice

/-! ### 1. Multiple-choice master LP `(MP)` and pure policy relaxation -/

section MasterLP
variable {J m : Type*} {K : J → Type*}

section MasterDefs
variable [Fintype J]

/-- Objective value `∑ j, (x j).sum (fun k w ↦ w * c j k)` of the multiple-choice master LP `(MP)`
over finitely supported column weights `x : ∀ j, K j →₀ ℝ`. -/
def masterObj (c : ∀ j, K j → ℝ) (x : ∀ j, K j →₀ ℝ) : ℝ :=
  ∑ j, (x j).sum fun k w ↦ w * c j k

lemma masterObj_def (c : ∀ j, K j → ℝ) (x : ∀ j, K j →₀ ℝ) :
    masterObj c x = ∑ j, (x j).sum fun k w ↦ w * c j k := rfl

@[simp, grind =] lemma masterObj_zero (c : ∀ j, K j → ℝ) :
    masterObj c (0 : ∀ j, K j →₀ ℝ) = 0 := by simp [masterObj_def]

/-- Linking resource consumption vector `fun i ↦ ∑ j, (x j).sum (fun k w ↦ w * R j k i)` of
finitely supported master weights `x : ∀ j, K j →₀ ℝ`. -/
def masterResource (R : ∀ j, K j → (m → ℝ)) (x : ∀ j, K j →₀ ℝ) : m → ℝ :=
  fun i ↦ ∑ j, (x j).sum fun k w ↦ w * R j k i

lemma masterResource_def (R : ∀ j, K j → (m → ℝ)) (x : ∀ j, K j →₀ ℝ) :
    masterResource R x = fun i ↦ ∑ j, (x j).sum fun k w ↦ w * R j k i := rfl

@[simp, grind =] lemma masterResource_apply (R : ∀ j, K j → (m → ℝ)) (x : ∀ j, K j →₀ ℝ) (i : m) :
    masterResource R x i = ∑ j, (x j).sum fun k w ↦ w * R j k i := rfl

/-- Primal feasibility for the multiple-choice master LP `(MP)`: linking resource caps
`masterResource R x i ≤ b i`, block convexity sums `(x j).sum (fun _ w ↦ w) = 1`, and
nonnegative weights `0 ≤ x j k`. -/
def IsMasterFeasible (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ) (x : ∀ j, K j →₀ ℝ) : Prop :=
  (∀ i, masterResource R x i ≤ b i) ∧ (∀ j, (x j).sum (fun _ w ↦ w) = 1) ∧ ∀ j k, 0 ≤ x j k

lemma isMasterFeasible_def (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ) (x : ∀ j, K j →₀ ℝ) :
    IsMasterFeasible R b x =
      ((∀ i, masterResource R x i ≤ b i) ∧ (∀ j, (x j).sum (fun _ w ↦ w) = 1) ∧
        ∀ j k, 0 ≤ x j k) := rfl

@[simp, grind =] lemma isMasterFeasible_iff {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {x : ∀ j, K j →₀ ℝ} :
    IsMasterFeasible R b x ↔
      (∀ i, masterResource R x i ≤ b i) ∧ (∀ j, (x j).sum (fun _ w ↦ w) = 1) ∧
        ∀ j k, 0 ≤ x j k := .rfl

/-- Resource cap bound for a feasible master solution. -/
theorem IsMasterFeasible.masterResource_le {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {x : ∀ j, K j →₀ ℝ} (hx : IsMasterFeasible R b x) (i : m) :
    masterResource R x i ≤ b i := hx.1 i

/-- Unit block weight sum for a feasible master solution. -/
theorem IsMasterFeasible.sum_eq_one {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {x : ∀ j, K j →₀ ℝ} (hx : IsMasterFeasible R b x) (j : J) :
    (x j).sum (fun _ w ↦ w) = 1 := hx.2.1 j

/-- Coordinatewise nonnegativity of a feasible master solution. -/
theorem IsMasterFeasible.nonneg {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {x : ∀ j, K j →₀ ℝ} (hx : IsMasterFeasible R b x) (j : J) (k : K j) :
    0 ≤ x j k := hx.2.2 j k

/-- Every individual column weight in a feasible master solution is at most `1`. -/
theorem IsMasterFeasible.le_one {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {x : ∀ j, K j →₀ ℝ} (hx : IsMasterFeasible R b x) (j : J) (k : K j) :
    x j k ≤ 1 := by
  by_cases hk : k ∈ (x j).support
  · rw [← hx.sum_eq_one j, Finsupp.sum]
    exact Finset.single_le_sum (fun k' _ ↦ hx.nonneg j k') hk
  · rw [Finsupp.notMem_support_iff.mp hk]; exact zero_le_one

/-- Optimality for the multiple-choice master LP `(MP)`: `x` is master feasible and minimizes
`masterObj c` over all master feasible finitely supported weight families. -/
def IsMasterOptimal (c : ∀ j, K j → ℝ) (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ)
    (x : ∀ j, K j →₀ ℝ) : Prop :=
  IsMasterFeasible R b x ∧ ∀ x', IsMasterFeasible R b x' → masterObj c x ≤ masterObj c x'

lemma isMasterOptimal_def (c : ∀ j, K j → ℝ) (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ)
    (x : ∀ j, K j →₀ ℝ) :
    IsMasterOptimal c R b x =
      (IsMasterFeasible R b x ∧ ∀ x', IsMasterFeasible R b x' → masterObj c x ≤ masterObj c x') :=
  rfl

@[simp, grind =] lemma isMasterOptimal_iff {c : ∀ j, K j → ℝ} {R : ∀ j, K j → (m → ℝ)}
    {b : m → ℝ} {x : ∀ j, K j →₀ ℝ} :
    IsMasterOptimal c R b x ↔
      IsMasterFeasible R b x ∧ ∀ x', IsMasterFeasible R b x' → masterObj c x ≤ masterObj c x' :=
  .rfl

/-- An optimal master LP solution is master feasible. -/
theorem IsMasterOptimal.isMasterFeasible {c : ∀ j, K j → ℝ} {R : ∀ j, K j → (m → ℝ)}
    {b : m → ℝ} {x : ∀ j, K j →₀ ℝ} (hx : IsMasterOptimal c R b x) :
    IsMasterFeasible R b x := hx.1

/-- An optimal master LP solution minimizes `masterObj c` against any feasible `x'`. -/
theorem IsMasterOptimal.le_masterObj {c : ∀ j, K j → ℝ} {R : ∀ j, K j → (m → ℝ)}
    {b : m → ℝ} {x x' : ∀ j, K j →₀ ℝ} (hx : IsMasterOptimal c R b x)
    (hx' : IsMasterFeasible R b x') : masterObj c x ≤ masterObj c x' := hx.2 x' hx'

end MasterDefs

/-! #### Pure (`{0, 1}`) policy profiles and binary exactness -/

section PurePolicies

/-- Feasibility of a pure policy profile `s : ∀ j, K j` under linking resource cap `b`. -/
def IsPureMasterFeasible [Fintype J] (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ) (s : ∀ j, K j) : Prop :=
  ∀ i, (∑ j, R j (s j) i) ≤ b i

lemma isPureMasterFeasible_def [Fintype J] (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ) (s : ∀ j, K j) :
    IsPureMasterFeasible R b s = (∀ i, (∑ j, R j (s j) i) ≤ b i) := rfl

@[simp, grind =] lemma isPureMasterFeasible_iff [Fintype J] {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {s : ∀ j, K j} :
    IsPureMasterFeasible R b s ↔ ∀ i, (∑ j, R j (s j) i) ≤ b i := .rfl

/-- Objective value `∑ j, c j (s j)` of a pure policy profile `s : ∀ j, K j`. -/
def pureMasterObj [Fintype J] (c : ∀ j, K j → ℝ) (s : ∀ j, K j) : ℝ :=
  ∑ j, c j (s j)

lemma pureMasterObj_def [Fintype J] (c : ∀ j, K j → ℝ) (s : ∀ j, K j) :
    pureMasterObj c s = ∑ j, c j (s j) := rfl

/-- Global optimality of a pure policy profile `s : ∀ j, K j` among all feasible pure profiles. -/
def IsPureMasterOptimal [Fintype J] (c : ∀ j, K j → ℝ) (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ)
    (s : ∀ j, K j) : Prop :=
  IsPureMasterFeasible R b s ∧
    ∀ s', IsPureMasterFeasible R b s' → pureMasterObj c s ≤ pureMasterObj c s'

lemma isPureMasterOptimal_def [Fintype J] (c : ∀ j, K j → ℝ) (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ)
    (s : ∀ j, K j) :
    IsPureMasterOptimal c R b s =
      (IsPureMasterFeasible R b s ∧
        ∀ s', IsPureMasterFeasible R b s' → pureMasterObj c s ≤ pureMasterObj c s') := rfl

@[simp, grind =] lemma isPureMasterOptimal_iff [Fintype J] {c : ∀ j, K j → ℝ}
    {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {s : ∀ j, K j} :
    IsPureMasterOptimal c R b s ↔
      IsPureMasterFeasible R b s ∧
        ∀ s', IsPureMasterFeasible R b s' → pureMasterObj c s ≤ pureMasterObj c s' := .rfl

/-- Embedding of a pure policy profile `s : ∀ j, K j` into master LP weights via point masses
`Finsupp.single (s j) 1`. -/
noncomputable def pureToMaster (s : ∀ j, K j) : ∀ j, K j →₀ ℝ :=
  fun j ↦ Finsupp.single (s j) 1

lemma pureToMaster_def (s : ∀ j, K j) :
    pureToMaster s = fun j ↦ Finsupp.single (s j) 1 := rfl

@[simp, grind =] lemma pureToMaster_apply (s : ∀ j, K j) (j : J) :
    pureToMaster s j = Finsupp.single (s j) 1 := rfl

theorem masterResource_pureToMaster [Fintype J] (R : ∀ j, K j → (m → ℝ))
    (s : ∀ j, K j) (i : m) :
    masterResource R (pureToMaster s) i = ∑ j, R j (s j) i := by simp [masterResource_apply]

/-- Evaluating `masterObj c` on `pureToMaster s` recovers `pureMasterObj c s`. -/
@[simp, grind =] theorem masterObj_pureToMaster [Fintype J] (c : ∀ j, K j → ℝ) (s : ∀ j, K j) :
    masterObj c (pureToMaster s) = pureMasterObj c s := by simp [masterObj_def, pureMasterObj_def]

/-- `pureToMaster s` is master feasible if and only if `s` is a feasible pure policy profile. -/
theorem isMasterFeasible_pureToMaster_iff [Fintype J] {R : ∀ j, K j → (m → ℝ)}
    {b : m → ℝ} {s : ∀ j, K j} :
    IsMasterFeasible R b (pureToMaster s) ↔ IsPureMasterFeasible R b s := by
  rw [isMasterFeasible_iff, isPureMasterFeasible_iff]
  refine ⟨fun h i ↦ by simpa using h.1 i, fun h ↦ ⟨fun i ↦ by simpa using h i,
    fun j ↦ by simp, fun j k ↦ ?_⟩⟩
  classical
  simp only [pureToMaster_apply, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- **LP relaxation lower bound**: any optimal solution `x` of `(MP)` lower-bounds the objective
of every feasible pure policy profile `s`. -/
theorem IsMasterOptimal.le_pureMasterObj [Fintype J] {c : ∀ j, K j → ℝ}
    {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {x : ∀ j, K j →₀ ℝ}
    (hx : IsMasterOptimal c R b x) {s : ∀ j, K j} (hs : IsPureMasterFeasible R b s) :
    masterObj c x ≤ pureMasterObj c s := by
  rw [← masterObj_pureToMaster]; exact hx.le_masterObj (isMasterFeasible_pureToMaster_iff.mpr hs)

/-- Predicate stating that a master weight family `x : ∀ j, K j →₀ ℝ` takes only `{0, 1}` values. -/
def IsBinaryMasterSol (x : ∀ j, K j →₀ ℝ) : Prop :=
  ∀ j k, x j k = 0 ∨ x j k = 1

lemma isBinaryMasterSol_def (x : ∀ j, K j →₀ ℝ) :
    IsBinaryMasterSol x = (∀ j k, x j k = 0 ∨ x j k = 1) := rfl

@[simp, grind =] lemma isBinaryMasterSol_iff {x : ∀ j, K j →₀ ℝ} :
    IsBinaryMasterSol x ↔ ∀ j k, x j k = 0 ∨ x j k = 1 := .rfl

theorem isBinaryMasterSol_pureToMaster (s : ∀ j, K j) :
    IsBinaryMasterSol (pureToMaster s) := by
  classical
  intro j k
  simp only [pureToMaster_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- **Binary exactness**: every binary feasible solution `x` of `(MP)` arises as `pureToMaster s`
for a feasible pure policy profile `s : ∀ j, K j` with matching objective value. -/
theorem exists_pureToMaster_of_isBinaryMasterSol [Fintype J] (c : ∀ j, K j → ℝ)
    {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {x : ∀ j, K j →₀ ℝ}
    (hx : IsMasterFeasible R b x) (hbin : IsBinaryMasterSol x) :
    ∃ s : ∀ j, K j,
      x = pureToMaster s ∧ IsPureMasterFeasible R b s ∧ pureMasterObj c s = masterObj c x := by
  classical
  have hex : ∀ j : J, ∃ k₀ : K j, x j = Finsupp.single k₀ 1 := fun j ↦ by
    have hsum := hx.sum_eq_one j
    have hne : (x j).support.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp; rw [Finsupp.sum, hemp, Finset.sum_empty] at hsum; norm_num at hsum
    obtain ⟨k₀, hk₀⟩ := hne
    have hxk₀ : x j k₀ = 1 := (hbin j k₀).resolve_left (Finsupp.mem_support_iff.mp hk₀)
    refine ⟨k₀, Finsupp.ext fun k ↦ ?_⟩
    rw [Finsupp.single_apply]
    split_ifs with hkk₀
    · subst hkk₀; exact hxk₀
    · by_contra hxk
      have hxk1 : x j k = 1 := (hbin j k).resolve_left hxk
      have hpair : ({k₀, k} : Finset (K j)) ⊆ (x j).support := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hk₀
        · exact Finsupp.mem_support_iff.mpr hxk
      have hle : ∑ u ∈ ({k₀, k} : Finset (K j)), x j u ≤ (x j).sum (fun _ w ↦ w) := by
        rw [Finsupp.sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hpair fun u _ _ ↦ hx.nonneg j u
      rw [Finset.sum_pair (Ne.symm hkk₀), hxk₀, hxk1, hsum] at hle; norm_num at hle
  choose s hs using hex
  have hx_eq : x = pureToMaster s := funext hs
  refine ⟨s, hx_eq, isMasterFeasible_pureToMaster_iff.mp (hx_eq ▸ hx), ?_⟩
  rw [hx_eq, masterObj_pureToMaster]

/-- Any binary optimal solution of `(MP)` induces a globally optimal pure policy profile `s`. -/
theorem IsMasterOptimal.exists_isPureMasterOptimal [Fintype J] {c : ∀ j, K j → ℝ}
    {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {x : ∀ j, K j →₀ ℝ}
    (hx : IsMasterOptimal c R b x) (hbin : IsBinaryMasterSol x) :
    ∃ s : ∀ j, K j,
      x = pureToMaster s ∧ IsPureMasterOptimal c R b s ∧ pureMasterObj c s = masterObj c x := by
  obtain ⟨s, hx_eq, hsFeas, hsObj⟩ :=
    exists_pureToMaster_of_isBinaryMasterSol c hx.isMasterFeasible hbin
  exact ⟨s, hx_eq, ⟨hsFeas, fun s' hs' ↦ hsObj.trans_le (hx.le_pureMasterObj hs')⟩, hsObj⟩

end PurePolicies

/-! ### 2. Master dual, column-generation pricing, and `(RMP)` strong duality -/

section MasterDualAndPricing
variable [Fintype m]

/-- Master dual objective `b ⬝ᵥ η + ∑ j, υ j` for resource multipliers `η : m → ℝ` and block
convexity multipliers `υ : J → ℝ`. -/
def masterDualObj [Fintype J] (b : m → ℝ) (η : m → ℝ) (υ : J → ℝ) : ℝ :=
  b ⬝ᵥ η + ∑ j, υ j

lemma masterDualObj_def [Fintype J] (b : m → ℝ) (η : m → ℝ) (υ : J → ℝ) :
    masterDualObj b η υ = b ⬝ᵥ η + ∑ j, υ j := rfl

/-- Column-generation reduced cost `c j k - (R j k ⬝ᵥ η) - υ j` of column `k : K j` in block `j`. -/
def reducedCost (c : ∀ j, K j → ℝ) (R : ∀ j, K j → (m → ℝ)) (η : m → ℝ) (υ : J → ℝ)
    (j : J) (k : K j) : ℝ :=
  c j k - (R j k ⬝ᵥ η) - υ j

lemma reducedCost_def (c : ∀ j, K j → ℝ) (R : ∀ j, K j → (m → ℝ)) (η : m → ℝ) (υ : J → ℝ)
    (j : J) (k : K j) :
    reducedCost c R η υ j k = c j k - (R j k ⬝ᵥ η) - υ j := rfl

/-- Master dual feasibility across arbitrary column families `K : J → Type*`: nonpositive linking
multipliers `η i ≤ 0` and nonnegative reduced costs `0 ≤ reducedCost c R η υ j k` for all `j, k`. -/
def IsMasterDualFeasible (c : ∀ j, K j → ℝ) (R : ∀ j, K j → (m → ℝ)) (η : m → ℝ)
    (υ : J → ℝ) : Prop :=
  (∀ i, η i ≤ 0) ∧ ∀ j k, 0 ≤ reducedCost c R η υ j k

lemma isMasterDualFeasible_def (c : ∀ j, K j → ℝ) (R : ∀ j, K j → (m → ℝ)) (η : m → ℝ)
    (υ : J → ℝ) :
    IsMasterDualFeasible c R η υ = ((∀ i, η i ≤ 0) ∧ ∀ j k, 0 ≤ reducedCost c R η υ j k) := rfl

@[simp, grind =] lemma isMasterDualFeasible_iff {c : ∀ j, K j → ℝ} {R : ∀ j, K j → (m → ℝ)}
    {η : m → ℝ} {υ : J → ℝ} :
    IsMasterDualFeasible c R η υ ↔ (∀ i, η i ≤ 0) ∧ ∀ j k, 0 ≤ reducedCost c R η υ j k := .rfl

/-- Resource dual multipliers of a dual-feasible pair are coordinatewise nonpositive. -/
theorem IsMasterDualFeasible.eta_nonpos {c : ∀ j, K j → ℝ} {R : ∀ j, K j → (m → ℝ)}
    {η : m → ℝ} {υ : J → ℝ} (hd : IsMasterDualFeasible c R η υ) (i : m) : η i ≤ 0 := hd.1 i

/-- Every column across all blocks has nonnegative reduced cost under a dual-feasible pair. -/
theorem IsMasterDualFeasible.reducedCost_nonneg {c : ∀ j, K j → ℝ} {R : ∀ j, K j → (m → ℝ)}
    {η : m → ℝ} {υ : J → ℝ} (hd : IsMasterDualFeasible c R η υ) (j : J) (k : K j) :
    0 ≤ reducedCost c R η υ j k := hd.2 j k

/-- **Exact master duality-gap identity**: for any master feasible `x` and arbitrary multipliers
`(η, υ)`, `masterObj c x - masterDualObj b η υ` decomposes into the reduced-cost inner product plus
the linking slack inner product `(b - masterResource R x) ⬝ᵥ (-η)`. -/
theorem masterObj_sub_masterDualObj_eq [Fintype J] (c : ∀ j, K j → ℝ)
    {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {x : ∀ j, K j →₀ ℝ}
    (η : m → ℝ) (υ : J → ℝ) (hx : IsMasterFeasible R b x) :
    masterObj c x - masterDualObj b η υ =
      (∑ j, (x j).sum fun k w ↦ w * reducedCost c R η υ j k) +
        (b - masterResource R x) ⬝ᵥ (-η) := by
  have hrc : ∑ j, (x j).sum (fun k w ↦ w * reducedCost c R η υ j k) =
      masterObj c x - (masterResource R x ⬝ᵥ η) - ∑ j, υ j := by
    have hblock : ∀ j : J,
        (x j).sum (fun k w ↦ w * reducedCost c R η υ j k) =
          (x j).sum (fun k w ↦ w * c j k) -
            (∑ i : m, ((x j).sum fun k w ↦ w * R j k i) * η i) - υ j := fun j ↦ by
      simp only [Finsupp.sum, reducedCost_def, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ k ∈ (x j).support, x j k * (R j k ⬝ᵥ η) =
          ∑ i : m, (∑ k ∈ (x j).support, x j k * R j k i) * η i := by
        simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : ∑ k ∈ (x j).support, x j k * υ j = υ j := by
        rw [← Finset.sum_mul]
        exact (congrArg (· * υ j) (hx.sum_eq_one j)).trans (one_mul _)
      rw [h1, h2]
    simp only [hblock, Finset.sum_sub_distrib, masterObj_def]
    have hres : ∑ j : J, ∑ i : m, ((x j).sum fun k w ↦ w * R j k i) * η i =
        masterResource R x ⬝ᵥ η := by
      rw [Finset.sum_comm]; simp [dotProduct, masterResource_apply, Finset.sum_mul]
    rw [hres]
  have hslack : (b - masterResource R x) ⬝ᵥ (-η) = -(b ⬝ᵥ η) + (masterResource R x ⬝ᵥ η) := by
    rw [dotProduct_neg, sub_dotProduct, neg_sub]; ring
  rw [hrc, hslack, masterDualObj_def]; ring

/-- **Master weak duality** over arbitrary (possibly infinite or uncountable) column families `K j`:
for any master feasible `x` and master dual feasible `(η, υ)`,
`masterDualObj b η υ ≤ masterObj c x`. -/
theorem masterDualObj_le_masterObj [Fintype J] {c : ∀ j, K j → ℝ} {R : ∀ j, K j → (m → ℝ)}
    {b : m → ℝ} {x : ∀ j, K j →₀ ℝ} {η : m → ℝ} {υ : J → ℝ}
    (hx : IsMasterFeasible R b x) (hd : IsMasterDualFeasible c R η υ) :
    masterDualObj b η υ ≤ masterObj c x := by
  rw [← sub_nonneg, masterObj_sub_masterDualObj_eq c η υ hx]
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Finset.sum_nonneg fun i _ ↦ ?_)
  · rw [Finsupp.sum]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hx.nonneg j k) (hd.reducedCost_nonneg j k)
  · exact mul_nonneg (sub_nonneg.mpr (hx.masterResource_le i)) (neg_nonneg.mpr (hd.eta_nonpos i))

/-- Zero duality gap between a master feasible `x` and a master dual feasible `(η, υ)` certifies
global `(MP)` optimality of `x`. -/
theorem isMasterOptimal_of_masterDualObj_eq [Fintype J] {c : ∀ j, K j → ℝ}
    {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {x : ∀ j, K j →₀ ℝ} {η : m → ℝ} {υ : J → ℝ}
    (hx : IsMasterFeasible R b x) (hd : IsMasterDualFeasible c R η υ)
    (hEq : masterObj c x = masterDualObj b η υ) :
    IsMasterOptimal c R b x :=
  ⟨hx, fun _ hx' ↦ hEq.trans_le (masterDualObj_le_masterObj hx' hd)⟩

end MasterDualAndPricing

/-! #### Restricted master problem `(RMP)`, lifting, and subset monotonicity -/

section RestrictedMasterMaps

/-- Zero-extension lift of `(RMP)` weights `w : ∀ j, S j → ℝ` to finitely supported master weights
`∀ j, K j →₀ ℝ`. -/
noncomputable def rmpToMaster (S : ∀ j, Finset (K j)) (w : ∀ j, S j → ℝ) : ∀ j, K j →₀ ℝ :=
  fun j ↦ ∑ k : S j, Finsupp.single k.val (w j k)

lemma rmpToMaster_def (S : ∀ j, Finset (K j)) (w : ∀ j, S j → ℝ) :
    rmpToMaster S w = fun j ↦ ∑ k : S j, Finsupp.single k.val (w j k) := rfl

private lemma finsupp_finset_sum_apply {α : Type*} {j : J} (s : Finset α) (g : α → K j →₀ ℝ)
    (k₀ : K j) : (∑ a ∈ s, g a) k₀ = ∑ a ∈ s, g a k₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma rmpToMaster_apply_coe (S : ∀ j, Finset (K j)) (w : ∀ j, S j → ℝ) (j : J)
    (k : S j) : rmpToMaster S w j k.val = w j k := by
  classical
  rw [rmpToMaster_def]; dsimp only
  rw [finsupp_finset_sum_apply, Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'; rw [Finsupp.single_eq_of_ne (Subtype.coe_ne_coe.mpr hk'.symm)]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private lemma rmpToMaster_apply_of_notMem (S : ∀ j, Finset (K j)) (w : ∀ j, S j → ℝ) (j : J)
    {k₀ : K j} (hk₀ : k₀ ∉ S j) : rmpToMaster S w j k₀ = 0 := by
  classical
  rw [rmpToMaster_def]; dsimp only; rw [finsupp_finset_sum_apply]
  exact Finset.sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne fun hEq ↦ hk₀ (hEq ▸ k.property)

private lemma rmpToMaster_sum_mul (S : ∀ j, Finset (K j)) (w : ∀ j, S j → ℝ) (j : J)
    (f : K j → ℝ) :
    (rmpToMaster S w j).sum (fun k u ↦ u * f k) = ∑ k : S j, w j k * f k.val := by
  classical
  rw [rmpToMaster_def]
  have hsum : ∀ s : Finset (S j),
      (∑ k ∈ s, Finsupp.single k.val (w j k)).sum (fun k u ↦ u * f k) =
        ∑ k ∈ s, (Finsupp.single k.val (w j k)).sum (fun k u ↦ u * f k) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), ih]
  rw [hsum]
  exact Finset.sum_congr rfl fun k _ ↦ Finsupp.sum_single_index (zero_mul _)

/-- Zero-extension of `(RMP)` weights along blockwise column inclusions `∀ j, S j ⊆ S' j`. -/
noncomputable def rmpEmbed {S S' : ∀ j, Finset (K j)} (_hSS' : ∀ j, S j ⊆ S' j)
    (w : ∀ j, S j → ℝ) : ∀ j, S' j → ℝ :=
  fun j k' ↦
    let _ := Classical.decEq (K j)
    if hk : k'.val ∈ S j then w j ⟨k'.val, hk⟩ else 0

lemma rmpEmbed_def {S S' : ∀ j, Finset (K j)} (hSS' : ∀ j, S j ⊆ S' j) (w : ∀ j, S j → ℝ) :
    rmpEmbed hSS' w = fun j k' ↦
      let _ := Classical.decEq (K j)
      if hk : k'.val ∈ S j then w j ⟨k'.val, hk⟩ else 0 := rfl

/-- `rmpEmbed` commutes with `rmpToMaster`. -/
@[simp] theorem rmpToMaster_rmpEmbed {S S' : ∀ j, Finset (K j)} (hSS' : ∀ j, S j ⊆ S' j)
    (w : ∀ j, S j → ℝ) :
    rmpToMaster S' (rmpEmbed hSS' w) = rmpToMaster S w := by
  classical
  ext j k₀
  by_cases hk₀ : k₀ ∈ S j
  · rw [rmpToMaster_apply_coe S' _ j ⟨k₀, hSS' j hk₀⟩, rmpToMaster_apply_coe S w j ⟨k₀, hk₀⟩]
    simp [rmpEmbed_def, hk₀]
  · rw [rmpToMaster_apply_of_notMem S w j hk₀]
    by_cases hk₀' : k₀ ∈ S' j
    · rw [rmpToMaster_apply_coe S' _ j ⟨k₀, hk₀'⟩]; simp [rmpEmbed_def, hk₀]
    · exact rmpToMaster_apply_of_notMem S' _ j hk₀'

end RestrictedMasterMaps

section RestrictedMaster
variable [Fintype J]

/-- Objective value `∑ j, ∑ k : S j, w j k * c j k.1` of the restricted master problem `(RMP)` over
finite column subsets `S : ∀ j, Finset (K j)`. -/
def rmpObj (c : ∀ j, K j → ℝ) (S : ∀ j, Finset (K j)) (w : ∀ j, S j → ℝ) : ℝ :=
  ∑ j, ∑ k : S j, w j k * c j k.val

lemma rmpObj_def (c : ∀ j, K j → ℝ) (S : ∀ j, Finset (K j)) (w : ∀ j, S j → ℝ) :
    rmpObj c S w = ∑ j, ∑ k : S j, w j k * c j k.val := rfl

/-- Linking resource consumption `fun i ↦ ∑ j, ∑ k : S j, w j k * R j k.1 i` of `(RMP)` weights. -/
def rmpResource (R : ∀ j, K j → (m → ℝ)) (S : ∀ j, Finset (K j)) (w : ∀ j, S j → ℝ) : m → ℝ :=
  fun i ↦ ∑ j, ∑ k : S j, w j k * R j k.val i

lemma rmpResource_def (R : ∀ j, K j → (m → ℝ)) (S : ∀ j, Finset (K j)) (w : ∀ j, S j → ℝ) :
    rmpResource R S w = fun i ↦ ∑ j, ∑ k : S j, w j k * R j k.val i := rfl

@[simp, grind =] lemma rmpResource_apply (R : ∀ j, K j → (m → ℝ)) (S : ∀ j, Finset (K j))
    (w : ∀ j, S j → ℝ) (i : m) :
    rmpResource R S w i = ∑ j, ∑ k : S j, w j k * R j k.val i := rfl

/-- Feasibility for the restricted master problem `(RMP)` over finite column subsets `S`. -/
def IsRestrictedMasterFeasible (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ) (S : ∀ j, Finset (K j))
    (w : ∀ j, S j → ℝ) : Prop :=
  (∀ i, rmpResource R S w i ≤ b i) ∧ (∀ j, ∑ k : S j, w j k = 1) ∧ ∀ j (k : S j), 0 ≤ w j k

lemma isRestrictedMasterFeasible_def (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ) (S : ∀ j, Finset (K j))
    (w : ∀ j, S j → ℝ) :
    IsRestrictedMasterFeasible R b S w =
      ((∀ i, rmpResource R S w i ≤ b i) ∧ (∀ j, ∑ k : S j, w j k = 1) ∧
        ∀ j (k : S j), 0 ≤ w j k) := rfl

@[simp, grind =] lemma isRestrictedMasterFeasible_iff {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} :
    IsRestrictedMasterFeasible R b S w ↔
      (∀ i, rmpResource R S w i ≤ b i) ∧ (∀ j, ∑ k : S j, w j k = 1) ∧
        ∀ j (k : S j), 0 ≤ w j k := .rfl

/-- Resource cap bound for a feasible `(RMP)` weight vector. -/
theorem IsRestrictedMasterFeasible.rmpResource_le {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} (hw : IsRestrictedMasterFeasible R b S w) (i : m) :
    rmpResource R S w i ≤ b i := hw.1 i

/-- Unit block weight sum for a feasible `(RMP)` weight vector. -/
theorem IsRestrictedMasterFeasible.sum_eq_one {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} (hw : IsRestrictedMasterFeasible R b S w) (j : J) :
    ∑ k : S j, w j k = 1 := hw.2.1 j

/-- Coordinatewise nonnegativity for a feasible `(RMP)` weight vector. -/
theorem IsRestrictedMasterFeasible.nonneg {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} (hw : IsRestrictedMasterFeasible R b S w)
    (j : J) (k : S j) : 0 ≤ w j k := hw.2.2 j k

/-- Every coordinate of a feasible `(RMP)` weight vector is at most `1`. -/
theorem IsRestrictedMasterFeasible.le_one {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} (hw : IsRestrictedMasterFeasible R b S w)
    (j : J) (k : S j) : w j k ≤ 1 := by
  rw [← hw.sum_eq_one j]
  exact Finset.single_le_sum (fun k' _ ↦ hw.nonneg j k') (Finset.mem_univ k)

/-- Feasible set `{w | IsRestrictedMasterFeasible R b S w}` of `(RMP)`. -/
def rmpFeasibleSet (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ) (S : ∀ j, Finset (K j)) :
    Set (∀ j, S j → ℝ) :=
  {w | IsRestrictedMasterFeasible R b S w}

lemma rmpFeasibleSet_def (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ) (S : ∀ j, Finset (K j)) :
    rmpFeasibleSet R b S = {w | IsRestrictedMasterFeasible R b S w} := rfl

@[simp, grind =] lemma mem_rmpFeasibleSet_iff {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} :
    w ∈ rmpFeasibleSet R b S ↔ IsRestrictedMasterFeasible R b S w := .rfl

/-- Optimality for the restricted master problem `(RMP)` over finite column subsets `S`. -/
def IsRestrictedMasterOptimal (c : ∀ j, K j → ℝ) (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ)
    (S : ∀ j, Finset (K j)) (w : ∀ j, S j → ℝ) : Prop :=
  IsRestrictedMasterFeasible R b S w ∧
    ∀ w', IsRestrictedMasterFeasible R b S w' → rmpObj c S w ≤ rmpObj c S w'

lemma isRestrictedMasterOptimal_def (c : ∀ j, K j → ℝ) (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ)
    (S : ∀ j, Finset (K j)) (w : ∀ j, S j → ℝ) :
    IsRestrictedMasterOptimal c R b S w =
      (IsRestrictedMasterFeasible R b S w ∧
        ∀ w', IsRestrictedMasterFeasible R b S w' → rmpObj c S w ≤ rmpObj c S w') := rfl

@[simp, grind =] lemma isRestrictedMasterOptimal_iff {c : ∀ j, K j → ℝ}
    {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} :
    IsRestrictedMasterOptimal c R b S w ↔
      IsRestrictedMasterFeasible R b S w ∧
        ∀ w', IsRestrictedMasterFeasible R b S w' → rmpObj c S w ≤ rmpObj c S w' := .rfl

/-- An optimal `(RMP)` solution is `(RMP)`-feasible. -/
theorem IsRestrictedMasterOptimal.isRestrictedMasterFeasible {c : ∀ j, K j → ℝ}
    {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ}
    (hw : IsRestrictedMasterOptimal c R b S w) : IsRestrictedMasterFeasible R b S w := hw.1

/-- An optimal `(RMP)` solution minimizes `rmpObj c S` over all `(RMP)`-feasible vectors. -/
theorem IsRestrictedMasterOptimal.le_rmpObj {c : ∀ j, K j → ℝ}
    {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {S : ∀ j, Finset (K j)} {w w' : ∀ j, S j → ℝ}
    (hw : IsRestrictedMasterOptimal c R b S w) (hw' : IsRestrictedMasterFeasible R b S w') :
    rmpObj c S w ≤ rmpObj c S w' := hw.2 w' hw'

/-- Lifting `(RMP)` weights via `rmpToMaster` preserves the objective value. -/
@[simp, grind =] theorem masterObj_rmpToMaster (c : ∀ j, K j → ℝ) (S : ∀ j, Finset (K j))
    (w : ∀ j, S j → ℝ) :
    masterObj c (rmpToMaster S w) = rmpObj c S w := by
  simp only [masterObj_def, rmpObj_def, rmpToMaster_sum_mul]

/-- Lifting `(RMP)` weights via `rmpToMaster` preserves linking resource consumption. -/
@[simp, grind =] theorem masterResource_rmpToMaster (R : ∀ j, K j → (m → ℝ))
    (S : ∀ j, Finset (K j)) (w : ∀ j, S j → ℝ) :
    masterResource R (rmpToMaster S w) = rmpResource R S w := by
  ext i; simp only [masterResource_apply, rmpResource_apply, rmpToMaster_sum_mul]

/-- `rmpToMaster S w` is master feasible if and only if `w` is `(RMP)`-feasible. -/
theorem isMasterFeasible_rmpToMaster_iff {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} :
    IsMasterFeasible R b (rmpToMaster S w) ↔ IsRestrictedMasterFeasible R b S w := by
  have hsum : ∀ j : J, (rmpToMaster S w j).sum (fun _ u ↦ u) = ∑ k : S j, w j k := fun j ↦ by
    simpa using rmpToMaster_sum_mul S w j (fun _ ↦ 1)
  rw [isMasterFeasible_iff, isRestrictedMasterFeasible_iff]
  simp only [masterResource_rmpToMaster, hsum]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h j k ↦ ?_, fun h j k₀ ↦ ?_⟩
  · simpa [rmpToMaster_apply_coe] using h j k.val
  · classical
    by_cases hk₀ : k₀ ∈ S j
    · simpa [rmpToMaster_apply_coe S w j ⟨k₀, hk₀⟩] using h j ⟨k₀, hk₀⟩
    · simp [rmpToMaster_apply_of_notMem S w j hk₀]

/-- Every `(RMP)`-feasible weight vector lifts to a feasible solution of `(MP)`. -/
theorem IsRestrictedMasterFeasible.to_isMasterFeasible {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} (hw : IsRestrictedMasterFeasible R b S w) :
    IsMasterFeasible R b (rmpToMaster S w) :=
  isMasterFeasible_rmpToMaster_iff.mpr hw

/-- Any optimal solution of `(MP)` lower-bounds the objective value of every `(RMP)`-feasible
solution over any finite column family `S`. -/
theorem IsMasterOptimal.le_rmpObj {c : ∀ j, K j → ℝ} {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {x : ∀ j, K j →₀ ℝ} (hx : IsMasterOptimal c R b x) {S : ∀ j, Finset (K j)}
    {w : ∀ j, S j → ℝ} (hw : IsRestrictedMasterFeasible R b S w) :
    masterObj c x ≤ rmpObj c S w := by
  rw [← masterObj_rmpToMaster]; exact hx.le_masterObj hw.to_isMasterFeasible

@[simp] theorem rmpObj_rmpEmbed (c : ∀ j, K j → ℝ) {S S' : ∀ j, Finset (K j)}
    (hSS' : ∀ j, S j ⊆ S' j) (w : ∀ j, S j → ℝ) :
    rmpObj c S' (rmpEmbed hSS' w) = rmpObj c S w := by
  rw [← masterObj_rmpToMaster, rmpToMaster_rmpEmbed, masterObj_rmpToMaster]

@[simp] theorem rmpResource_rmpEmbed (R : ∀ j, K j → (m → ℝ)) {S S' : ∀ j, Finset (K j)}
    (hSS' : ∀ j, S j ⊆ S' j) (w : ∀ j, S j → ℝ) :
    rmpResource R S' (rmpEmbed hSS' w) = rmpResource R S w := by
  rw [← masterResource_rmpToMaster, rmpToMaster_rmpEmbed, masterResource_rmpToMaster]

theorem isRestrictedMasterFeasible_rmpEmbed_iff {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S S' : ∀ j, Finset (K j)} (hSS' : ∀ j, S j ⊆ S' j) {w : ∀ j, S j → ℝ} :
    IsRestrictedMasterFeasible R b S' (rmpEmbed hSS' w) ↔ IsRestrictedMasterFeasible R b S w := by
  rw [← isMasterFeasible_rmpToMaster_iff, rmpToMaster_rmpEmbed, isMasterFeasible_rmpToMaster_iff]

/-- **Subset monotonicity of `(RMP)`**: enlarging the active column subsets `S j ⊆ S' j` can only
decrease or preserve the optimal `(RMP)` objective value. -/
theorem IsRestrictedMasterOptimal.rmpObj_le_of_subset {c : ∀ j, K j → ℝ}
    {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {S S' : ∀ j, Finset (K j)}
    {w : ∀ j, S j → ℝ} {w' : ∀ j, S' j → ℝ}
    (hw' : IsRestrictedMasterOptimal c R b S' w') (hSS' : ∀ j, S j ⊆ S' j)
    (hw : IsRestrictedMasterFeasible R b S w) :
    rmpObj c S' w' ≤ rmpObj c S w := by
  rw [← rmpObj_rmpEmbed c hSS' w]
  exact hw'.le_rmpObj ((isRestrictedMasterFeasible_rmpEmbed_iff hSS').mpr hw)

end RestrictedMaster

/-! #### Standard-form reduction of `(RMP)`, strong duality, and pricing certificates -/

section RmpStandardReduction

private noncomputable def rmpStdMatrix (R : ∀ j, K j → (m → ℝ)) (S : ∀ j, Finset (K j)) :
    Matrix (m ⊕ J) ((Σ j : J, S j) ⊕ m) ℝ :=
  let _ := Classical.decEq m
  let _ := Classical.decEq J
  Matrix.of fun r col ↦ match r, col with
    | .inl i, .inl jk => R jk.1 jk.2.val i
    | .inl i, .inr i' => if i = i' then 1 else 0
    | .inr j, .inl jk => if j = jk.1 then 1 else 0
    | .inr _, .inr _ => 0

private def rmpStdRhs (b : m → ℝ) : m ⊕ J → ℝ := Sum.elim b fun _ ↦ 1

private def rmpStdCost (c : ∀ j, K j → ℝ) (S : ∀ j, Finset (K j)) : (Σ j : J, S j) ⊕ m → ℝ :=
  Sum.elim (fun jk ↦ c jk.1 jk.2.val) 0

private def rmpFromStdVec (S : ∀ j, Finset (K j)) (z : (Σ j : J, S j) ⊕ m → ℝ) :
    ∀ j, S j → ℝ := fun j k ↦ z (.inl ⟨j, k⟩)

section RmpStandardReductionVec
variable [Fintype J]

private def rmpStdVec (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ) (S : ∀ j, Finset (K j))
    (w : ∀ j, S j → ℝ) : (Σ j : J, S j) ⊕ m → ℝ :=
  Sum.elim (fun jk ↦ w jk.1 jk.2) fun i ↦ b i - rmpResource R S w i

private lemma rmpFromStdVec_rmpStdVec (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ)
    (S : ∀ j, Finset (K j)) (w : ∀ j, S j → ℝ) :
    rmpFromStdVec S (rmpStdVec R b S w) = w := rfl

end RmpStandardReductionVec

section RmpStandardReductionLemmas
variable [Fintype J] [Fintype m]

private lemma rmpStdMatrix_mulVec_inl (R : ∀ j, K j → (m → ℝ)) (S : ∀ j, Finset (K j))
    (z : (Σ j : J, S j) ⊕ m → ℝ) (i : m) :
    (rmpStdMatrix R S *ᵥ z) (.inl i) = rmpResource R S (rmpFromStdVec S z) i + z (.inr i) := by
  classical
  simp only [rmpStdMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, rmpResource_apply,
    rmpFromStdVec, Fintype.sum_sigma]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma rmpStdMatrix_mulVec_inr (R : ∀ j, K j → (m → ℝ)) (S : ∀ j, Finset (K j))
    (z : (Σ j : J, S j) ⊕ m → ℝ) (j : J) :
    (rmpStdMatrix R S *ᵥ z) (.inr j) = ∑ k : S j, z (.inl ⟨j, k⟩) := by
  classical
  simp only [rmpStdMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
    zero_mul, Finset.sum_const_zero, add_zero, ite_mul, one_mul, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [Ne.symm hj']
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma rmpStdCost_dotProduct (c : ∀ j, K j → ℝ) (S : ∀ j, Finset (K j))
    (z : (Σ j : J, S j) ⊕ m → ℝ) :
    rmpStdCost c S ⬝ᵥ z = rmpObj c S (rmpFromStdVec S z) := by
  simp only [rmpStdCost, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_sigma, rmpObj_def,
    rmpFromStdVec]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma rmpStdRhs_dotProduct (b : m → ℝ) (y : m ⊕ J → ℝ) :
    rmpStdRhs b ⬝ᵥ y = masterDualObj b (fun i ↦ y (.inl i)) (fun j ↦ y (.inr j)) := by
  simp [rmpStdRhs, masterDualObj_def, dotProduct, Fintype.sum_sum_type]

private lemma isPrimalFeasible_rmpStdVec_of_rmp {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} (hw : IsRestrictedMasterFeasible R b S w) :
    IsPrimalFeasible (rmpStdMatrix R S) (rmpStdRhs b) (rmpStdVec R b S w) := by
  rw [isPrimalFeasible_iff]
  refine ⟨funext fun r ↦ ?_, fun col ↦ ?_⟩
  · cases r with
    | inl i => rw [rmpStdMatrix_mulVec_inl, rmpFromStdVec_rmpStdVec]; simp [rmpStdVec, rmpStdRhs]
    | inr j => rw [rmpStdMatrix_mulVec_inr]; simpa [rmpStdVec, rmpStdRhs] using hw.sum_eq_one j
  · cases col with
    | inl jk => exact hw.nonneg jk.1 jk.2
    | inr i => exact sub_nonneg.mpr (hw.rmpResource_le i)

private lemma isRestrictedMasterFeasible_of_std {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {z : (Σ j : J, S j) ⊕ m → ℝ}
    (hz : IsPrimalFeasible (rmpStdMatrix R S) (rmpStdRhs b) z) :
    IsRestrictedMasterFeasible R b S (rmpFromStdVec S z) ∧
      z = rmpStdVec R b S (rmpFromStdVec S z) := by
  have hinl : ∀ i : m, rmpResource R S (rmpFromStdVec S z) i + z (.inr i) = b i := fun i ↦ by
    simpa [rmpStdMatrix_mulVec_inl, rmpStdRhs] using congrFun hz.mulVec_eq (.inl i)
  have hinr : ∀ j : J, ∑ k : S j, z (.inl ⟨j, k⟩) = 1 := fun j ↦ by
    simpa [rmpStdMatrix_mulVec_inr, rmpStdRhs] using congrFun hz.mulVec_eq (.inr j)
  refine ⟨⟨fun i ↦ by linarith [hinl i, hz.nonneg (.inr i)], hinr,
    fun j k ↦ hz.nonneg (.inl ⟨j, k⟩)⟩, funext fun col ↦ ?_⟩
  cases col with
  | inl jk => rfl
  | inr i => simp only [rmpStdVec, Sum.elim_inr]; linarith [hinl i]

private lemma isDualFeasible_rmpStdMatrix_iff {c : ∀ j, K j → ℝ} {R : ∀ j, K j → (m → ℝ)}
    {S : ∀ j, Finset (K j)} {y : m ⊕ J → ℝ} :
    IsDualFeasible (rmpStdMatrix R S) (rmpStdCost c S) y ↔
      (∀ i : m, y (.inl i) ≤ 0) ∧
        ∀ j (k : S j), 0 ≤ reducedCost c R (fun i ↦ y (.inl i)) (fun j' ↦ y (.inr j')) j k.val := by
  classical
  rw [isDualFeasible_iff, Sum.forall, Sigma.forall, and_comm]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ forall_congr' fun k ↦ ?_)
  · simp [rmpStdMatrix, rmpStdCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp only [rmpStdMatrix, rmpStdCost, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.sum_sum_type, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Sum.elim_inl, reducedCost_def]
    constructor <;> intro h <;> linarith

private lemma exists_isDualFeasible_rmpStdMatrix (c : ∀ j, K j → ℝ) (R : ∀ j, K j → (m → ℝ))
    (S : ∀ j, Finset (K j)) :
    ∃ y : m ⊕ J → ℝ, IsDualFeasible (rmpStdMatrix R S) (rmpStdCost c S) y := by
  refine ⟨Sum.elim 0 (fun j ↦ -∑ k : S j, |c j k.val|), isDualFeasible_rmpStdMatrix_iff.mpr
    ⟨fun _ ↦ le_rfl, fun j k ↦ ?_⟩⟩
  simp only [Sum.elim_inl, Sum.elim_inr, reducedCost_def, dotProduct_zero, sub_zero, sub_neg_eq_add]
  have hle : |c j k.val| ≤ ∑ k' : S j, |c j k'.val| :=
    Finset.single_le_sum (fun k' _ ↦ abs_nonneg (c j k'.val)) (Finset.mem_univ k)
  linarith [neg_abs_le (c j k.val)]

/-- **`(RMP)` strong duality from feasibility**: whenever `(rmpFeasibleSet R b S).Nonempty`, there
exist an optimal `(RMP)` solution `wStar` and dual multipliers `(η, υ)` with `η ≤ 0`, nonnegative
reduced costs on all active subsets `S j`, and zero duality gap
`rmpObj c S wStar = masterDualObj b η υ`. -/
theorem exists_rmpOptimal_and_dual_of_feasible (c : ∀ j, K j → ℝ)
    {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {S : ∀ j, Finset (K j)}
    (hfeas : (rmpFeasibleSet R b S).Nonempty) :
    ∃ (wStar : ∀ j, S j → ℝ) (η : m → ℝ) (υ : J → ℝ),
      IsRestrictedMasterOptimal c R b S wStar ∧
        (∀ i, η i ≤ 0) ∧
        (∀ j (k : S j), 0 ≤ reducedCost c R η υ j k.val) ∧
        rmpObj c S wStar = masterDualObj b η υ := by
  obtain ⟨w₀, hw₀⟩ := hfeas
  obtain ⟨z, y, hz, hy, hEq⟩ := exists_isPrimalOptimal_and_isDualOptimal_of_feasible
    ⟨rmpStdVec R b S w₀, isPrimalFeasible_rmpStdVec_of_rmp hw₀⟩
    (exists_isDualFeasible_rmpStdMatrix c R S)
  have hz_rmp := (isRestrictedMasterFeasible_of_std hz.isPrimalFeasible).1
  have hy_rmp := isDualFeasible_rmpStdMatrix_iff.mp hy.isDualFeasible
  rw [rmpStdCost_dotProduct, rmpStdRhs_dotProduct] at hEq
  refine ⟨rmpFromStdVec S z, fun i ↦ y (.inl i), fun j ↦ y (.inr j), ⟨hz_rmp, fun w' hw' ↦ ?_⟩,
    hy_rmp.1, hy_rmp.2, hEq⟩
  simpa [rmpStdCost_dotProduct, rmpFromStdVec_rmpStdVec] using
    hz.le_dotProduct (isPrimalFeasible_rmpStdVec_of_rmp hw')

/-- Every `(RMP)`-optimal solution `wStar` admits dual multipliers `(η, υ)` with `η ≤ 0`,
nonnegative reduced costs on `S`, and `rmpObj c S wStar = masterDualObj b η υ`. -/
theorem IsRestrictedMasterOptimal.exists_dual_eq {c : ∀ j, K j → ℝ}
    {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {S : ∀ j, Finset (K j)} {wStar : ∀ j, S j → ℝ}
    (hwStar : IsRestrictedMasterOptimal c R b S wStar) :
    ∃ (η : m → ℝ) (υ : J → ℝ),
      (∀ i, η i ≤ 0) ∧
        (∀ j (k : S j), 0 ≤ reducedCost c R η υ j k.val) ∧
        rmpObj c S wStar = masterDualObj b η υ := by
  have hzOpt : IsPrimalOptimal (rmpStdMatrix R S) (rmpStdRhs b) (rmpStdCost c S)
      (rmpStdVec R b S wStar) := by
    refine ⟨isPrimalFeasible_rmpStdVec_of_rmp hwStar.isRestrictedMasterFeasible, fun z hz ↦ ?_⟩
    rw [rmpStdCost_dotProduct, rmpStdCost_dotProduct, rmpFromStdVec_rmpStdVec]
    exact hwStar.le_rmpObj (isRestrictedMasterFeasible_of_std hz).1
  obtain ⟨y, hy, hEq⟩ := exists_isDualFeasible_of_isPrimalOptimal hzOpt
  have hy_rmp := isDualFeasible_rmpStdMatrix_iff.mp hy
  rw [rmpStdCost_dotProduct, rmpFromStdVec_rmpStdVec, rmpStdRhs_dotProduct] at hEq
  exact ⟨fun i ↦ y (.inl i), fun j ↦ y (.inr j), hy_rmp.1, hy_rmp.2, hEq.symm⟩

/-- **Column-generation global `(MP)` optimality certificate**: if `wStar` is `(RMP)`-feasible,
`η ≤ 0`, `rmpObj c S wStar = masterDualObj b η υ`, and `0 ≤ reducedCost c R η υ j k` across *all*
columns `k : K j` of *every* block `j : J`, then `rmpToMaster S wStar` is globally optimal for the
full master problem `(MP)`. -/
theorem isMasterOptimal_rmpToMaster_of_nonneg_reducedCost {c : ∀ j, K j → ℝ}
    {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {S : ∀ j, Finset (K j)} {wStar : ∀ j, S j → ℝ}
    {η : m → ℝ} {υ : J → ℝ} (hw : IsRestrictedMasterFeasible R b S wStar)
    (hη : ∀ i, η i ≤ 0) (hEq : rmpObj c S wStar = masterDualObj b η υ)
    (hrc : ∀ j (k : K j), 0 ≤ reducedCost c R η υ j k) :
    IsMasterOptimal c R b (rmpToMaster S wStar) :=
  isMasterOptimal_of_masterDualObj_eq hw.to_isMasterFeasible ⟨hη, hrc⟩
    ((masterObj_rmpToMaster c S wStar).trans hEq)

/-- **Negative reduced cost necessity**: if `η ≤ 0`, `rmpObj c S wStar = masterDualObj b η υ`, and
some master-feasible `x` achieves strictly smaller objective `masterObj c x < rmpObj c S wStar`,
then there exists a block `j : J` and a column `k : K j` with `reducedCost c R η υ j k < 0`. -/
theorem exists_reducedCost_lt_zero_of_lt {c : ∀ j, K j → ℝ} {R : ∀ j, K j → (m → ℝ)}
    {b : m → ℝ} {S : ∀ j, Finset (K j)} {wStar : ∀ j, S j → ℝ} {η : m → ℝ} {υ : J → ℝ}
    {x : ∀ j, K j →₀ ℝ} (hη : ∀ i, η i ≤ 0)
    (hEq : rmpObj c S wStar = masterDualObj b η υ)
    (hx : IsMasterFeasible R b x) (hlt : masterObj c x < rmpObj c S wStar) :
    ∃ j : J, ∃ k : K j, reducedCost c R η υ j k < 0 := by
  by_contra h; push Not at h
  have hle := masterDualObj_le_masterObj hx ⟨hη, h⟩; linarith

end RmpStandardReductionLemmas

end RmpStandardReduction

/-! ### 3. Compactness, extreme-point attainment, and fractionality bounds -/

section RmpCompactAndExtremeAttainment
variable [Fintype J]

/-- The `(RMP)` feasible set `rmpFeasibleSet R b S` is convex over `ℝ`. -/
theorem convex_rmpFeasibleSet (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ) (S : ∀ j, Finset (K j)) :
    Convex ℝ (rmpFeasibleSet R b S) := by
  intro w₁ hw₁ w₂ hw₂ a bSeg ha hbSeg hab
  rw [mem_rmpFeasibleSet_iff, isRestrictedMasterFeasible_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j k ↦
    add_nonneg (mul_nonneg ha (hw₁.nonneg j k)) (mul_nonneg hbSeg (hw₂.nonneg j k))⟩
  · have hlin : rmpResource R S (a • w₁ + bSeg • w₂) i =
        a * rmpResource R S w₁ i + bSeg * rmpResource R S w₂ i := by
      simp only [rmpResource_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin]
    calc a * rmpResource R S w₁ i + bSeg * rmpResource R S w₂ i
        ≤ a * b i + bSeg * b i := add_le_add (mul_le_mul_of_nonneg_left (hw₁.rmpResource_le i) ha)
            (mul_le_mul_of_nonneg_left (hw₂.rmpResource_le i) hbSeg)
      _ = b i := by rw [← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw₁.sum_eq_one j, hw₂.sum_eq_one j, mul_one, hab]

/-- The `(RMP)` feasible set `rmpFeasibleSet R b S` is closed in `∀ j, S j → ℝ`. -/
theorem isClosed_rmpFeasibleSet (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ) (S : ∀ j, Finset (K j)) :
    IsClosed (rmpFeasibleSet R b S) := by
  have hEq : rmpFeasibleSet R b S =
      (⋂ i : m, {w : ∀ j, S j → ℝ | rmpResource R S w i ≤ b i}) ∩
        ((⋂ j : J, {w : ∀ j, S j → ℝ | (∑ k : S j, w j k) = 1}) ∩
          ⋂ (j : J) (k : S j), {w : ∀ j, S j → ℝ | 0 ≤ w j k}) := by
    ext w; simp [mem_rmpFeasibleSet_iff, isRestrictedMasterFeasible_iff]
  rw [hEq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_)
    (IsClosed.inter (isClosed_iInter fun j ↦ ?_)
      (isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ ?_))
  · refine isClosed_le ?_ continuous_const; unfold rmpResource; fun_prop
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_le continuous_const ((continuous_apply k).comp (continuous_apply j))

/-- The `(RMP)` feasible set `rmpFeasibleSet R b S` is compact in `∀ j, S j → ℝ`. -/
theorem isCompact_rmpFeasibleSet (R : ∀ j, K j → (m → ℝ)) (b : m → ℝ) (S : ∀ j, Finset (K j)) :
    IsCompact (rmpFeasibleSet R b S) := by
  have hbox : IsCompact
      (Set.pi Set.univ fun j : J ↦ Set.pi Set.univ fun _ : S j ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset (isClosed_rmpFeasibleSet R b S)
    fun w hw j _ k _ ↦ ⟨hw.nonneg j k, hw.le_one j k⟩

/-- **Extreme-point optimal attainment for `(RMP)`**: whenever `(rmpFeasibleSet R b S).Nonempty`,
there exists an extreme point `wStar ∈ (rmpFeasibleSet R b S).extremePoints ℝ` that is optimal for
`(RMP)`. -/
theorem exists_mem_extremePoints_isRestrictedMasterOptimal (c : ∀ j, K j → ℝ)
    {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {S : ∀ j, Finset (K j)}
    (hfeas : (rmpFeasibleSet R b S).Nonempty) :
    ∃ wStar ∈ (rmpFeasibleSet R b S).extremePoints ℝ,
      IsRestrictedMasterOptimal c R b S wStar := by
  have hcontObj : Continuous (rmpObj c S) := by unfold rmpObj; fun_prop
  have hcompF := isCompact_rmpFeasibleSet R b S
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hcompF.exists_isMinOn hfeas hcontObj.continuousOn
  let optFace : Set (∀ j, S j → ℝ) :=
    {w ∈ rmpFeasibleSet R b S | rmpObj c S w ≤ rmpObj c S w₀}
  have hopt_closed : IsClosed optFace :=
    (isClosed_rmpFeasibleSet R b S).inter (isClosed_le hcontObj continuous_const)
  have hopt_comp : IsCompact optFace := hcompF.of_isClosed_subset hopt_closed fun _ hw ↦ hw.1
  let sqNorm : (∀ j, S j → ℝ) → ℝ := fun w ↦ ∑ j : J, ∑ k : S j, (w j k) ^ 2
  have hcontSq : Continuous sqNorm := by dsimp [sqNorm]; fun_prop
  obtain ⟨wStar, ⟨hwStar_mem, hwStar_le⟩, hwStar_max⟩ :=
    hopt_comp.exists_isMaxOn ⟨w₀, hw₀_mem, le_rfl⟩ hcontSq.continuousOn
  refine ⟨wStar, mem_extremePoints_iff_left.mpr ⟨hwStar_mem, ?_⟩,
    ⟨hwStar_mem, fun w' hw' ↦ hwStar_le.trans (isMinOn_iff.mp hw₀_min w' hw')⟩⟩
  intro w₁ hw₁ w₂ hw₂ ⟨a, bSeg, ha, hbSeg, hab, hcomb⟩
  have hobj_comb : rmpObj c S wStar = a * rmpObj c S w₁ + bSeg * rmpObj c S w₂ := by
    rw [← hcomb]
    simp only [rmpObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hopt_mem : ∀ {u v : ∀ j, S j → ℝ} {α β : ℝ},
      u ∈ rmpFeasibleSet R b S → v ∈ rmpFeasibleSet R b S → 0 < α → 0 ≤ β → α + β = 1 →
      rmpObj c S wStar = α * rmpObj c S u + β * rmpObj c S v → u ∈ optFace := by
    intro u v α β hu hv hα hβ hαβ hEq
    refine ⟨hu, ?_⟩
    by_contra hlt; push Not at hlt
    have h1 : α * rmpObj c S w₀ < α * rmpObj c S u := mul_lt_mul_of_pos_left hlt hα
    have h2 : β * rmpObj c S w₀ ≤ β * rmpObj c S v :=
      mul_le_mul_of_nonneg_left (isMinOn_iff.mp hw₀_min v hv) hβ
    have h3 : rmpObj c S w₀ = α * rmpObj c S w₀ + β * rmpObj c S w₀ := by
      rw [← add_mul, hαβ, one_mul]
    linarith
  have hw₁_opt : w₁ ∈ optFace := hopt_mem hw₁ hw₂ ha hbSeg.le hab hobj_comb
  have hw₂_opt : w₂ ∈ optFace := hopt_mem hw₂ hw₁ hbSeg ha.le (by linarith) (by linarith)
  have hsq₁ : sqNorm w₁ ≤ sqNorm wStar := isMaxOn_iff.mp hwStar_max w₁ hw₁_opt
  have hsq₂ : sqNorm w₂ ≤ sqNorm wStar := isMaxOn_iff.mp hwStar_max w₂ hw₂_opt
  have hid : ∑ j : J, ∑ k : S j, a * bSeg * (w₁ j k - w₂ j k) ^ 2 =
      a * sqNorm w₁ + bSeg * sqNorm w₂ - sqNorm wStar := by
    have hb_eq : bSeg = 1 - a := by linarith
    rw [← hcomb]
    simp only [sqNorm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hb_eq]; ring
  have hnonpos : ∑ j : J, ∑ k : S j, a * bSeg * (w₁ j k - w₂ j k) ^ 2 ≤ 0 := by
    rw [hid]
    have h3 : a * sqNorm wStar + bSeg * sqNorm wStar = sqNorm wStar := by
      rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left hsq₁ ha.le, mul_le_mul_of_nonneg_left hsq₂ hbSeg.le]
  have hnonneg : ∀ j : J, ∀ k : S j, 0 ≤ a * bSeg * (w₁ j k - w₂ j k) ^ 2 := fun j k ↦
    mul_nonneg (mul_nonneg ha.le hbSeg.le) (sq_nonneg _)
  have hsum_zero : ∑ j : J, ∑ k : S j, a * bSeg * (w₁ j k - w₂ j k) ^ 2 = 0 :=
    le_antisymm hnonpos (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hnonneg j k)
  have hw₁₂ : w₁ = w₂ := funext fun j ↦ funext fun k ↦ by
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      Finset.sum_nonneg fun k' _ ↦ hnonneg j' k').mp hsum_zero j (Finset.mem_univ j)
    have hjk := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ hnonneg j k').mp
      hj k (Finset.mem_univ k)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hjk).resolve_left (mul_ne_zero ha.ne' hbSeg.ne')))
  rw [← hcomb, ← hw₁₂, ← add_smul, hab, one_smul]

end RmpCompactAndExtremeAttainment

/-! #### Fractional blocks and extreme-point fractionality bounds -/

section FractionalityBounds

/-- Block `j : J` is *fractional* under `w : ∀ j, S j → ℝ` if some active column `k : S j` has
strictly fractional weight `0 < w j k ∧ w j k < 1`. -/
def IsFractionalBlock {S : ∀ j, Finset (K j)} (w : ∀ j, S j → ℝ) (j : J) : Prop :=
  ∃ k : S j, 0 < w j k ∧ w j k < 1

lemma isFractionalBlock_def {S : ∀ j, Finset (K j)} (w : ∀ j, S j → ℝ) (j : J) :
    IsFractionalBlock w j = (∃ k : S j, 0 < w j k ∧ w j k < 1) := rfl

@[simp, grind =] lemma isFractionalBlock_iff {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} {j : J} :
    IsFractionalBlock w j ↔ ∃ k : S j, 0 < w j k ∧ w j k < 1 := .rfl

/-- Classical decidability of `IsFractionalBlock w j` for finite support counting. -/
noncomputable instance instDecidableIsFractionalBlock {S : ∀ j, Finset (K j)}
    (w : ∀ j, S j → ℝ) (j : J) : Decidable (IsFractionalBlock w j) :=
  Classical.propDecidable _

section FeasibleBlockProperties
variable [Fintype J]

/-- For a feasible `(RMP)` weight vector `w`, block `j` is non-fractional if and only if all of its
weights take binary values `0` or `1`. -/
theorem not_isFractionalBlock_iff {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ} {S : ∀ j, Finset (K j)}
    {w : ∀ j, S j → ℝ} (hw : w ∈ rmpFeasibleSet R b S) {j : J} :
    ¬ IsFractionalBlock w j ↔ ∀ k : S j, w j k = 0 ∨ w j k = 1 := by
  rw [isFractionalBlock_iff]; push Not
  refine forall_congr' fun k ↦ ?_
  have h0 : 0 ≤ w j k := hw.nonneg j k
  have h1 : w j k ≤ 1 := hw.le_one j k
  constructor
  · intro hk
    rcases h0.eq_or_lt with heq | hpos
    · exact .inl heq.symm
    · exact .inr (le_antisymm h1 (hk hpos))
  · rintro (heq | heq) hpos <;> linarith

/-- Every block of a feasible `(RMP)` weight vector has at least one nonzero column weight. -/
theorem one_le_card_support_of_mem_rmpFeasibleSet {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} (hw : w ∈ rmpFeasibleSet R b S) (j : J) :
    1 ≤ (Finset.univ.filter fun k : S j ↦ w j k ≠ 0).card := by
  rw [Finset.one_le_card]; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hall : ∀ k : S j, w j k = 0 := fun k ↦ by
    by_contra hk
    have hmem : k ∈ Finset.univ.filter (fun k' : S j ↦ w j k' ≠ 0) := by simp [hk]
    rw [hemp] at hmem; exact Finset.notMem_empty k hmem
  have hsum := hw.sum_eq_one j; simp [hall] at hsum

/-- Every fractional block of a feasible `(RMP)` weight vector has at least `2` nonzero weights. -/
theorem two_le_card_support_of_isFractionalBlock {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} (hw : w ∈ rmpFeasibleSet R b S) {j : J}
    (hf : IsFractionalBlock w j) :
    2 ≤ (Finset.univ.filter fun k : S j ↦ w j k ≠ 0).card := by
  obtain ⟨k₁, hk₁_pos, hk₁_lt⟩ := hf
  have hex : ∃ k₂ : S j, k₂ ≠ k₁ ∧ w j k₂ ≠ 0 := by
    by_contra h; push Not at h
    have hsum := hw.sum_eq_one j
    rw [Finset.sum_eq_single k₁ (fun k _ hk ↦ h k hk)
      (fun hk₁ ↦ False.elim (hk₁ (Finset.mem_univ k₁)))] at hsum
    linarith
  obtain ⟨k₂, hk₂₁, hk₂_ne⟩ := hex
  exact Finset.one_lt_card_iff.mpr
    ⟨k₁, k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁_pos.ne'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₂_ne⟩, hk₂₁.symm⟩

end FeasibleBlockProperties

section ExtremeSupportBounds
variable [Fintype J] [Fintype m]

private lemma mem_extremePoints_rmpStdVec_of_rmp {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ}
    (hw : w ∈ (rmpFeasibleSet R b S).extremePoints ℝ) :
    rmpStdVec R b S w ∈
      (primalFeasibleSet (rmpStdMatrix R S) (rmpStdRhs b)).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left] at hw ⊢
  refine ⟨isPrimalFeasible_rmpStdVec_of_rmp hw.1,
    fun z₁ hz₁ z₂ hz₂ ⟨a, bSeg, ha, hbSeg, hab, h⟩ ↦ ?_⟩
  obtain ⟨hw₁, hz₁_eq⟩ := isRestrictedMasterFeasible_of_std hz₁
  obtain ⟨hw₂, hz₂_eq⟩ := isRestrictedMasterFeasible_of_std hz₂
  have hseg : w ∈ openSegment ℝ (rmpFromStdVec S z₁) (rmpFromStdVec S z₂) := by
    refine ⟨a, bSeg, ha, hbSeg, hab, ?_⟩
    ext j k; simpa [rmpFromStdVec, rmpStdVec] using congrFun h (.inl ⟨j, k⟩)
  rw [hz₁_eq, hw.2 _ hw₁ _ hw₂ hseg]

private lemma sum_card_support_add_card_slack_le {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ}
    (hw : w ∈ (rmpFeasibleSet R b S).extremePoints ℝ) :
    (∑ j : J, (Finset.univ.filter fun k : S j ↦ w j k ≠ 0).card) +
      (Finset.univ.filter fun i : m ↦ rmpResource R S w i < b i).card ≤
        Fintype.card m + Fintype.card J := by
  classical
  have hcard := card_support_le_of_mem_extremePoints_primalFeasibleSet
    (mem_extremePoints_rmpStdVec_of_rmp hw)
  rw [Fintype.card_sum] at hcard
  have hsplit : (Finset.univ.filter fun col : (Σ j : J, S j) ⊕ m ↦ rmpStdVec R b S w col ≠ 0).card =
      (∑ j : J, (Finset.univ.filter fun k : S j ↦ w j k ≠ 0).card) +
        (Finset.univ.filter fun i : m ↦ rmpResource R S w i < b i).card := by
    rw [← Fintype.card_subtype]
    have hEq : {col : (Σ j : J, S j) ⊕ m // rmpStdVec R b S w col ≠ 0} ≃
        ({jk : Σ j : J, S j // w jk.1 jk.2 ≠ 0} ⊕
          {i : m // rmpResource R S w i < b i}) :=
      { toFun := fun ⟨col, hcol⟩ ↦ match col with
          | .inl jk => .inl ⟨jk, hcol⟩
          | .inr i => .inr ⟨i, lt_of_le_of_ne (hw.1.rmpResource_le i)
              (fun hEq ↦ hcol (by
                simp only [rmpStdVec, Sum.elim_inr, sub_eq_zero]
                exact hEq.symm))⟩
        invFun := fun s ↦ match s with
          | .inl ⟨jk, hjk⟩ => ⟨.inl jk, hjk⟩
          | .inr ⟨i, hi⟩ => ⟨.inr i, sub_ne_zero.mpr hi.ne'⟩
        left_inv := fun ⟨col, _⟩ ↦ by cases col <;> rfl
        right_inv := fun s ↦ by cases s <;> rfl }
    rw [Fintype.card_congr hEq, Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
    congr 1
    have hSig : {jk : Σ j : J, S j // w jk.1 jk.2 ≠ 0} ≃ Σ j : J, {k : S j // w j k ≠ 0} :=
      { toFun := fun ⟨⟨j, k⟩, h⟩ ↦ ⟨j, ⟨k, h⟩⟩
        invFun := fun ⟨j, ⟨k, h⟩⟩ ↦ ⟨⟨j, k⟩, h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr hSig, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ Fintype.card_subtype _
  linarith

/-- **Joint fractional-block and strict-slack bound**: at any extreme point `w` of
`rmpFeasibleSet R b S`, the number of fractional blocks plus the number of strictly slack linking
resource constraints is at most `Fintype.card m`. -/
theorem card_fractionalBlocks_add_card_slack_le {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} [DecidablePred (IsFractionalBlock w)]
    (hw : w ∈ (rmpFeasibleSet R b S).extremePoints ℝ) :
    (Finset.univ.filter (IsFractionalBlock w)).card +
      (Finset.univ.filter fun i : m ↦ rmpResource R S w i < b i).card ≤ Fintype.card m := by
  have hsum := sum_card_support_add_card_slack_le hw
  have hblock : ∀ j : J,
      1 + (if IsFractionalBlock w j then 1 else 0) ≤
        (Finset.univ.filter fun k : S j ↦ w j k ≠ 0).card := fun j ↦ by
    split_ifs with hf
    · exact two_le_card_support_of_isFractionalBlock hw.1 hf
    · simpa using one_le_card_support_of_mem_rmpFeasibleSet hw.1 j
  have hle : Fintype.card J + (Finset.univ.filter (IsFractionalBlock w)).card ≤
      ∑ j : J, (Finset.univ.filter fun k : S j ↦ w j k ≠ 0).card := by
    calc Fintype.card J + (Finset.univ.filter (IsFractionalBlock w)).card
        = ∑ j : J, (1 + if IsFractionalBlock w j then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
            Finset.sum_boole, Nat.cast_id]
      _ ≤ ∑ j : J, (Finset.univ.filter fun k : S j ↦ w j k ≠ 0).card :=
          Finset.sum_le_sum fun j _ ↦ hblock j
  omega

/-- **Global extreme-point fractionality bound**: at any extreme point `w` of
`rmpFeasibleSet R b S`, at most `Fintype.card m` blocks have fractional weights. -/
theorem card_fractionalBlocks_le {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} [DecidablePred (IsFractionalBlock w)]
    (hw : w ∈ (rmpFeasibleSet R b S).extremePoints ℝ) :
    (Finset.univ.filter (IsFractionalBlock w)).card ≤ Fintype.card m := by
  have h := card_fractionalBlocks_add_card_slack_le hw; omega

/-- **Per-block active-column bound**: at any extreme point `w` of `rmpFeasibleSet R b S`, every
block `j : J` has at most `Fintype.card m + 1` nonzero column weights. -/
theorem card_support_block_le {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ}
    (hw : w ∈ (rmpFeasibleSet R b S).extremePoints ℝ) (j₀ : J) :
    (Finset.univ.filter fun k : S j₀ ↦ w j₀ k ≠ 0).card ≤ Fintype.card m + 1 := by
  classical
  have hsum := sum_card_support_add_card_slack_le hw
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun j : J ↦ (Finset.univ.filter fun k : S j ↦ w j k ≠ 0).card) (Finset.mem_univ j₀)).symm
  have herase : Fintype.card J - 1 ≤
      ∑ j ∈ Finset.univ.erase j₀, (Finset.univ.filter fun k : S j ↦ w j k ≠ 0).card := by
    calc Fintype.card J - 1
        = (Finset.univ.erase j₀).card := (Finset.card_erase_of_mem (Finset.mem_univ j₀)).symm
      _ = ∑ _j ∈ Finset.univ.erase j₀, 1 := by simp
      _ ≤ ∑ j ∈ Finset.univ.erase j₀, (Finset.univ.filter fun k : S j ↦ w j k ≠ 0).card :=
          Finset.sum_le_sum fun j _ ↦ one_le_card_support_of_mem_rmpFeasibleSet hw.1 j
  have hpos : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr ⟨j₀⟩
  omega

/-! #### Single-resource (`Fintype.card m ≤ 1` and `[Unique m]`) specializations -/

/-- Under at most one linking resource (`Fintype.card m ≤ 1`), any extreme point of
`rmpFeasibleSet R b S` has at most `1` fractional block. -/
theorem card_fractionalBlocks_le_one_of_card_le_one {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} [DecidablePred (IsFractionalBlock w)]
    (hw : w ∈ (rmpFeasibleSet R b S).extremePoints ℝ) (hm : Fintype.card m ≤ 1) :
    (Finset.univ.filter (IsFractionalBlock w)).card ≤ 1 :=
  (card_fractionalBlocks_le hw).trans hm

/-- Under at most one linking resource (`Fintype.card m ≤ 1`), at most one block `j : J` can be
fractional at an extreme point of `rmpFeasibleSet R b S`. -/
theorem eq_of_isFractionalBlock_of_card_le_one {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ}
    (hw : w ∈ (rmpFeasibleSet R b S).extremePoints ℝ) (hm : Fintype.card m ≤ 1)
    {j₁ j₂ : J} (hj₁ : IsFractionalBlock w j₁) (hj₂ : IsFractionalBlock w j₂) :
    j₁ = j₂ :=
  Finset.card_le_one.mp (card_fractionalBlocks_le_one_of_card_le_one hw hm)
    j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩)
    j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂⟩)

/-- Under at most one linking resource (`Fintype.card m ≤ 1`), every block at an extreme point of
`rmpFeasibleSet R b S` activates at most `2` columns. -/
theorem card_support_block_le_two_of_card_le_one {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ}
    (hw : w ∈ (rmpFeasibleSet R b S).extremePoints ℝ) (hm : Fintype.card m ≤ 1) (j : J) :
    (Finset.univ.filter fun k : S j ↦ w j k ≠ 0).card ≤ 2 := by
  have h := card_support_block_le hw j; omega

/-- Under a single linking resource (`Fintype.card m = 1`) that is strictly slack at an extreme
point `w` (`∀ i : m, rmpResource R S w i < b i`), `w` is completely binary (`0` or `1`) across all
blocks and columns. -/
theorem binary_of_mem_extremePoints_of_strict_slack {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ}
    (hw : w ∈ (rmpFeasibleSet R b S).extremePoints ℝ) (hm : Fintype.card m = 1)
    (hslack : ∀ i : m, rmpResource R S w i < b i) (j : J) (k : S j) :
    w j k = 0 ∨ w j k = 1 := by
  have hslack_card : (Finset.univ.filter fun i : m ↦ rmpResource R S w i < b i).card = 1 := by
    rw [Finset.filter_true_of_mem fun i _ ↦ hslack i, Finset.card_univ, hm]
  have hbound := card_fractionalBlocks_add_card_slack_le hw
  have hzero : (Finset.univ.filter (IsFractionalBlock w)).card = 0 := by omega
  have hnot : ¬ IsFractionalBlock w j := fun hf ↦ by
    have hpos : 0 < (Finset.univ.filter (IsFractionalBlock w)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hf⟩⟩
    omega
  exact (not_isFractionalBlock_iff hw.1).mp hnot k

end ExtremeSupportBounds

section SingleResourceUnique
variable [Fintype J] [Unique m]

/-- Single-resource (`[Unique m]`, e.g. `m = Unit`) extreme-point fractionality bound: at most `1`
fractional block. -/
theorem card_fractionalBlocks_le_one_unique {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ} [DecidablePred (IsFractionalBlock w)]
    (hw : w ∈ (rmpFeasibleSet R b S).extremePoints ℝ) :
    (Finset.univ.filter (IsFractionalBlock w)).card ≤ 1 :=
  card_fractionalBlocks_le_one_of_card_le_one hw (by simp)

/-- Single-resource (`[Unique m]`) per-block active-column bound: at most `2` nonzero weights per
block at any extreme point. -/
theorem card_support_block_le_two_unique {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ}
    (hw : w ∈ (rmpFeasibleSet R b S).extremePoints ℝ) (j : J) :
    (Finset.univ.filter fun k : S j ↦ w j k ≠ 0).card ≤ 2 :=
  card_support_block_le_two_of_card_le_one hw (by simp) j

/-- Single-resource (`[Unique m]`) strict-slack binary exactness: if the unique resource cap is
strictly slack at an extreme point `w`, then every weight `w j k` is `0` or `1`. -/
theorem binary_of_mem_extremePoints_of_strict_slack_unique {R : ∀ j, K j → (m → ℝ)} {b : m → ℝ}
    {S : ∀ j, Finset (K j)} {w : ∀ j, S j → ℝ}
    (hw : w ∈ (rmpFeasibleSet R b S).extremePoints ℝ)
    (hslack : rmpResource R S w default < b default) (j : J) (k : S j) :
    w j k = 0 ∨ w j k = 1 :=
  binary_of_mem_extremePoints_of_strict_slack hw Fintype.card_unique
    (fun i ↦ by rw [Unique.eq_default i]; exact hslack) j k

end SingleResourceUnique

end FractionalityBounds

end MasterLP

/-! ### 4. Nontrivial `Fin 2` witnesses (binary and sharp 1-fractional-block extreme points) -/

section Witnesses

private lemma sum_univ_fin2_indicator (a b : ℝ) :
    (∑ k : (Finset.univ : Finset (Fin 2)), if k.val = 0 then a else b) = a + b := by
  change ∑ k ∈ (Finset.univ : Finset (Fin 2)).attach, (if k.val = 0 then a else b) = a + b
  rw [Finset.sum_attach (Finset.univ : Finset (Fin 2)) (fun k : Fin 2 ↦ if k = 0 then a else b),
    Fin.sum_univ_two]
  norm_num

/-- Concrete `Fin 2` witness on `J = Fin 2, m = Unit, K _ = Fin 2` exhibiting a strictly slack
binary extreme point of `rmpFeasibleSet` that is simultaneously `(RMP)`-optimal and globally
`(MP)`-optimal with `0` fractional blocks. -/
theorem exists_binary_extremePoint_witness_fin2 :
    ∃ (c : ∀ _ : Fin 2, Fin 2 → ℝ) (R : ∀ _ : Fin 2, Fin 2 → Unit → ℝ) (b : Unit → ℝ)
      (S : ∀ _ : Fin 2, Finset (Fin 2)) (w : ∀ j, S j → ℝ),
      w ∈ (rmpFeasibleSet R b S).extremePoints ℝ ∧
        IsRestrictedMasterOptimal c R b S w ∧
        IsMasterOptimal c R b (rmpToMaster S w) ∧
        rmpResource R S w () < b () ∧
        (Finset.univ.filter (IsFractionalBlock w)).card = 0 := by
  let c : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ k ↦ if k = 0 then 0 else 1
  let R : ∀ _ : Fin 2, Fin 2 → Unit → ℝ := fun _ k _ ↦ if k = 0 then 0 else 1
  let b : Unit → ℝ := fun _ ↦ 1
  let S : ∀ _ : Fin 2, Finset (Fin 2) := fun _ ↦ Finset.univ
  let w : ∀ j, S j → ℝ := fun _ k ↦ if k.val = 0 then 1 else 0
  have hw_feas : IsRestrictedMasterFeasible R b S w := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ (sum_univ_fin2_indicator 1 0).trans (by norm_num), fun j k ↦ ?_⟩
    · norm_num [rmpResource_apply, w, R, S, Finset.sum_coe_sort, Fin.sum_univ_two]
    · dsimp [w]; split_ifs <;> norm_num
  have hw_ext : w ∈ (rmpFeasibleSet R b S).extremePoints ℝ := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hw_feas, fun w₁ hw₁ w₂ hw₂ ⟨a, bSeg, ha, hbSeg, hab, hcomb⟩ ↦ ?_⟩
    ext j ⟨k, hk⟩
    have hsum₁ : w₁ j ⟨0, Finset.mem_univ 0⟩ + w₁ j ⟨1, Finset.mem_univ 1⟩ = 1 := by
      simpa [S, Finset.sum_coe_sort, Fin.sum_univ_two] using hw₁.sum_eq_one j
    have h1 := congrFun (congrFun hcomb j) ⟨1, Finset.mem_univ 1⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, one_ne_zero, ↓reduceIte] at h1
    have hw₁_1 : w₁ j ⟨1, Finset.mem_univ 1⟩ = 0 := by
      have hn₁ := mul_nonneg ha.le (hw₁.nonneg j ⟨1, Finset.mem_univ 1⟩)
      have hn₂ := mul_nonneg hbSeg.le (hw₂.nonneg j ⟨1, Finset.mem_univ 1⟩)
      exact (mul_eq_zero.mp (by linarith)).resolve_left ha.ne'
    fin_cases k
    · simp [w]; linarith
    · simp [w, hw₁_1]
  have hw_mopt : IsMasterOptimal c R b (rmpToMaster S w) := by
    refine isMasterOptimal_rmpToMaster_of_nonneg_reducedCost (η := fun _ ↦ 0) (υ := fun _ ↦ 0)
      hw_feas (fun _ ↦ le_rfl) ?_ fun j k ↦ ?_
    · norm_num [rmpObj_def, masterDualObj_def, w, c, S, Finset.sum_coe_sort, Fin.sum_univ_two]
    · fin_cases k <;> norm_num [reducedCost_def, c, R]
  have hw_ropt : IsRestrictedMasterOptimal c R b S w :=
    ⟨hw_feas, fun w' hw' ↦ by
      have hle := hw_mopt.le_rmpObj hw'; rwa [masterObj_rmpToMaster] at hle⟩
  have hslack : rmpResource R S w () < b () := by
    norm_num [rmpResource_apply, w, R, b, S, Finset.sum_coe_sort, Fin.sum_univ_two]
  have hzero : (Finset.univ.filter (IsFractionalBlock w)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; rw [not_isFractionalBlock_iff hw_feas]; intro ⟨k, _⟩; fin_cases k <;> simp [w]
  exact ⟨c, R, b, S, w, hw_ext, hw_ropt, hw_mopt, hslack, hzero⟩

/-- Concrete `Fin 2` witness on `J = Fin 2, m = Unit, K _ = Fin 2` exhibiting a sharp
`1`-fractional-block extreme point of `rmpFeasibleSet` (attaining `card_fractionalBlocks_le` with
`1 = Fintype.card Unit` and `card_support_block_le` with `2 = Fintype.card Unit + 1`) that is
simultaneously `(RMP)`-optimal and globally `(MP)`-optimal. -/
theorem exists_sharp_fractional_extremePoint_witness_fin2 :
    ∃ (c : ∀ _ : Fin 2, Fin 2 → ℝ) (R : ∀ _ : Fin 2, Fin 2 → Unit → ℝ) (b : Unit → ℝ)
      (S : ∀ _ : Fin 2, Finset (Fin 2)) (w : ∀ j, S j → ℝ),
      w ∈ (rmpFeasibleSet R b S).extremePoints ℝ ∧
        IsRestrictedMasterOptimal c R b S w ∧
        IsMasterOptimal c R b (rmpToMaster S w) ∧
        (Finset.univ.filter (IsFractionalBlock w)).card = 1 ∧
        (Finset.univ.filter fun k : S 0 ↦ w 0 k ≠ 0).card = 2 := by
  let c : ∀ _ : Fin 2, Fin 2 → ℝ := fun j k ↦
    if j = 0 then (if k = 0 then 0 else -2) else (if k = 0 then 0 else 1)
  let R : ∀ _ : Fin 2, Fin 2 → Unit → ℝ := fun _ k _ ↦ if k = 0 then 0 else 1
  let b : Unit → ℝ := fun _ ↦ 1 / 2
  let S : ∀ _ : Fin 2, Finset (Fin 2) := fun _ ↦ Finset.univ
  let w : ∀ j, S j → ℝ := fun j k ↦
    if j = 0 then 1 / 2 else (if k.val = 0 then 1 else 0)
  have hw_feas : IsRestrictedMasterFeasible R b S w := by
    refine ⟨fun _ ↦ ?_, fun j ↦ ?_, fun j k ↦ ?_⟩
    · norm_num [rmpResource_apply, w, R, b, S, Finset.sum_coe_sort, Fin.sum_univ_two]
    · fin_cases j
      · norm_num [w, S, Finset.sum_coe_sort, Fin.sum_univ_two]
      · exact (sum_univ_fin2_indicator 1 0).trans (by norm_num)
    · dsimp [w]; split_ifs <;> norm_num
  have hw_ext : w ∈ (rmpFeasibleSet R b S).extremePoints ℝ := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hw_feas, fun w₁ hw₁ w₂ hw₂ ⟨a, bSeg, ha, hbSeg, hab, hcomb⟩ ↦ ?_⟩
    have h11 := congrFun (congrFun hcomb 1) ⟨1, Finset.mem_univ 1⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, one_ne_zero, ↓reduceIte] at h11
    have hw₁_11 : w₁ 1 ⟨1, Finset.mem_univ 1⟩ = 0 := by
      have hn₁ := mul_nonneg ha.le (hw₁.nonneg 1 ⟨1, Finset.mem_univ 1⟩)
      have hn₂ := mul_nonneg hbSeg.le (hw₂.nonneg 1 ⟨1, Finset.mem_univ 1⟩)
      exact (mul_eq_zero.mp (by linarith)).resolve_left ha.ne'
    have hw₂_11 : w₂ 1 ⟨1, Finset.mem_univ 1⟩ = 0 := by
      have hn₁ := mul_nonneg ha.le (hw₁.nonneg 1 ⟨1, Finset.mem_univ 1⟩)
      have hn₂ := mul_nonneg hbSeg.le (hw₂.nonneg 1 ⟨1, Finset.mem_univ 1⟩)
      exact (mul_eq_zero.mp (by linarith)).resolve_left hbSeg.ne'
    have hsum₁_1 : w₁ 1 ⟨0, Finset.mem_univ 0⟩ + w₁ 1 ⟨1, Finset.mem_univ 1⟩ = 1 := by
      simpa [S, Finset.sum_coe_sort, Fin.sum_univ_two] using hw₁.sum_eq_one 1
    have hres₁ : w₁ 0 ⟨1, Finset.mem_univ 1⟩ + w₁ 1 ⟨1, Finset.mem_univ 1⟩ ≤ 1 / 2 := by
      simpa [rmpResource_apply, R, b, S, Finset.sum_coe_sort, Fin.sum_univ_two]
        using hw₁.rmpResource_le ()
    have hres₂ : w₂ 0 ⟨1, Finset.mem_univ 1⟩ + w₂ 1 ⟨1, Finset.mem_univ 1⟩ ≤ 1 / 2 := by
      simpa [rmpResource_apply, R, b, S, Finset.sum_coe_sort, Fin.sum_univ_two]
        using hw₂.rmpResource_le ()
    have h01 := congrFun (congrFun hcomb 0) ⟨1, Finset.mem_univ 1⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, ↓reduceIte] at h01
    have hw₁_01 : w₁ 0 ⟨1, Finset.mem_univ 1⟩ = 1 / 2 := by
      have hle₁ : a * w₁ 0 ⟨1, Finset.mem_univ 1⟩ ≤ a * (1 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      have hle₂ : bSeg * w₂ 0 ⟨1, Finset.mem_univ 1⟩ ≤ bSeg * (1 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hbSeg.le
      have hhalf : a * (1 / 2 : ℝ) + bSeg * (1 / 2) = 1 / 2 := by linarith
      exact mul_left_cancel₀ ha.ne' (by linarith)
    have hsum₁_0 : w₁ 0 ⟨0, Finset.mem_univ 0⟩ + w₁ 0 ⟨1, Finset.mem_univ 1⟩ = 1 := by
      simpa [S, Finset.sum_coe_sort, Fin.sum_univ_two] using hw₁.sum_eq_one 0
    ext j ⟨k, _⟩
    fin_cases j <;> fin_cases k <;> simp [w] <;> linarith
  have hw_mopt : IsMasterOptimal c R b (rmpToMaster S w) := by
    refine isMasterOptimal_rmpToMaster_of_nonneg_reducedCost (η := fun _ ↦ -2) (υ := fun _ ↦ 0)
      hw_feas (fun _ ↦ by norm_num) ?_ fun j k ↦ ?_
    · norm_num [rmpObj_def, masterDualObj_def, w, c, b, S, Finset.sum_coe_sort, Fin.sum_univ_two]
    · fin_cases j <;> fin_cases k <;> norm_num [reducedCost_def, c, R]
  have hw_ropt : IsRestrictedMasterOptimal c R b S w :=
    ⟨hw_feas, fun w' hw' ↦ by
      have hle := hw_mopt.le_rmpObj hw'; rwa [masterObj_rmpToMaster] at hle⟩
  have hfrac0 : IsFractionalBlock w 0 :=
    ⟨⟨0, Finset.mem_univ 0⟩, by norm_num [w], by norm_num [w]⟩
  have hfrac1 : ¬ IsFractionalBlock w 1 := by
    rw [not_isFractionalBlock_iff hw_feas]; intro ⟨k, _⟩; fin_cases k <;> simp [w]
  have hcard_frac : (Finset.univ.filter (IsFractionalBlock w)).card = 1 := by
    have hEq : Finset.univ.filter (IsFractionalBlock w) = {0} := by
      ext j
      fin_cases j
      · exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfrac0⟩)
          (Finset.mem_singleton.mpr rfl)
      · exact iff_of_false (fun hm ↦ hfrac1 (Finset.mem_filter.mp hm).2) (by decide)
    rw [hEq, Finset.card_singleton]
  have hcard_supp : (Finset.univ.filter fun k : S 0 ↦ w 0 k ≠ 0).card = 2 := by
    have hEq : (Finset.univ.filter fun k : S 0 ↦ w 0 k ≠ 0) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ ↦ by norm_num [w]
    rw [hEq, Finset.card_univ]; simp [S]
  exact ⟨c, R, b, S, w, hw_ext, hw_ropt, hw_mopt, hcard_frac, hcard_supp⟩

/-- Negative `Fin 2` witness for `IsMasterFeasible` (violates unit block sum). -/
theorem exists_not_isMasterFeasible_fin2 :
    ∃ x : Fin 2 → (Fin 2 →₀ ℝ),
      ¬ IsMasterFeasible (fun _ _ (_ : Unit) ↦ 0) (fun _ ↦ 1) x :=
  ⟨0, fun h ↦ by have h0 := h.sum_eq_one 0; simp at h0⟩

/-- Negative `Fin 2` witness for `IsMasterDualFeasible` (violates nonpositivity `η ≤ 0`). -/
theorem exists_not_isMasterDualFeasible_fin2 :
    ∃ (η : Unit → ℝ) (υ : Fin 2 → ℝ),
      ¬ IsMasterDualFeasible (K := fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ 0)
          (fun _ _ _ ↦ 0) η υ :=
  ⟨fun _ ↦ 1, 0, fun h ↦ by have h0 := h.eta_nonpos (); norm_num at h0⟩

end Witnesses

end LinearProgramming.MultipleChoice
