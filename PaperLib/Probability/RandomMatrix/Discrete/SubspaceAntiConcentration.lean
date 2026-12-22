module

public import PaperLib.Probability.RandomMatrix.Discrete.QuantileMixture
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coordinate Pivots, Coupled Hybrid Ensembles, and the Odlyzko Sparsity Bound

This module establishes the linear-algebraic and combinatorial small-ball ingredients for discrete
three-point random matrices:
1. **Coordinate pivot sets and codimension anti-concentration**
   (`ProbabilityTheory.exists_pivot_finset_of_submodule`,
   `ProbabilityTheory.threePointCube_mem_submodule_le_pow_codim`): every subspace $S \le
   \mathbb{R}^n$ of dimension $d$ injects onto $d$ pivot coordinates, yielding
   $\tau_\beta^{\otimes [n]}(Y \in S) \le q^{n - d}$ whenever $1 - \beta \le q$.
2. **Coupled hybrid row space and resampling identities**
   (`ProbabilityTheory.coupledProb`, `ProbabilityTheory.hybridRowVec`,
   `ProbabilityTheory.coupledProb_mem_subspace_snd_le`,
   `ProbabilityTheory.coupledProb_mem_subspace_fst_le`): finite product coupling of lazy symmetric
   rows ($\tau_\alpha$) and shifted three-point rows ($\tau_{\alpha_0}$).
3. **Odlyzko sparse-orthogonal bound**
   (`ProbabilityTheory.coupledProb_exists_sparse_orth_le`): for any subset $I' \subseteq [n]$ of
   size $m' \ge s_0$, the probability that the span of the $I'$-rows admits a nonzero orthogonal
   vector of support $< s_0$ is at most $s_0^2 n^{2 s_0} q_{\max}^{m' - s_0}$.

## Main declarations

- `ProbabilityTheory.exists_pivot_finset_of_submodule`,
  `ProbabilityTheory.threePointCube_mem_submodule_le_pow_codim`: coordinate pivot subset of size
  $\mathrm{finrank}\,S$ and codimension subspace hitting bound.
- `ProbabilityTheory.RowCube`, `ProbabilityTheory.coupledWeight`, `ProbabilityTheory.coupledProb`,
  `ProbabilityTheory.hybridRowVec`: coupled finite row ensemble and hybrid row vectors.
- `ProbabilityTheory.coupledProb_exists_sparse_orth_le`: Odlyzko's polynomial-times-exponential
  bound on sparse orthogonal vectors to $m' \ge s_0$ independent three-point rows.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Coordinate Pivot Sets and Subspace Codimension Anti-Concentration -/

section PivotCodimension

private lemma exists_erase_vanishing_trivial {n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    {T : Finset (Fin n)} (hT_inj : ∀ x ∈ S, (∀ j ∈ T, x j = 0) → x = 0)
    (hgt : Module.finrank ℝ S < T.card) :
    ∃ j₀ ∈ T, ∀ x ∈ S, (∀ j ∈ T.erase j₀, x j = 0) → x = 0 := by
  classical
  by_contra hno
  push Not at hno
  have hex : ∀ j : T, ∃ v : S,
      (∀ k ∈ T.erase j.val, (v : Fin n → ℝ) k = 0) ∧ (v : Fin n → ℝ) j.val ≠ 0 := by
    intro ⟨j, hjT⟩
    obtain ⟨x, hxS, hx_er, hx_ne⟩ := hno j hjT
    have hxj_ne : x j ≠ 0 := by
      intro hxj0
      apply hx_ne
      refine hT_inj x hxS fun k hkT ↦ ?_
      by_cases hkj : k = j
      · subst hkj; exact hxj0
      · exact hx_er k (Finset.mem_erase.mpr ⟨hkj, hkT⟩)
    exact ⟨⟨x, hxS⟩, hx_er, hxj_ne⟩
  choose v hv_er hv_diag using hex
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have heval : (∑ i : T, c i • (v i : Fin n → ℝ)) j.val = 0 := by
      have hval : ((∑ i : T, c i • v i : S) : Fin n → ℝ) j.val = 0 := by
        rw [hc]; rfl
      simpa using hval
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
    have hsingle : (∑ i : T, c i * (v i : Fin n → ℝ) j.val) = c j * (v j : Fin n → ℝ) j.val := by
      refine Finset.sum_eq_single j (fun i _ hij ↦ ?_)
        (fun hj_not ↦ absurd (Finset.mem_univ j) hj_not)
      have hne_val : j.val ≠ i.val := fun h ↦ hij (Subtype.ext h.symm)
      have hz : (v i : Fin n → ℝ) j.val = 0 :=
        hv_er i j.val (Finset.mem_erase.mpr ⟨hne_val, j.property⟩)
      rw [hz, mul_zero]
    rw [hsingle] at heval
    exact (mul_eq_zero.mp heval).resolve_right (hv_diag j)
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_coe] at hle
  omega

/-- **Coordinate pivot lemma**: for every subspace $S \le (\mathrm{Fin}\, n \to \mathbb{R})$, there
exists a coordinate subset $J \subseteq \mathrm{Fin}\, n$ with $|J| = \mathrm{finrank}\,\mathbb{R}\,
S$ such that any vector in $S$ vanishing on $J$ is identically zero. -/
lemma exists_pivot_finset_of_submodule {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) :
    ∃ J : Finset (Fin n), J.card = Module.finrank ℝ S ∧
      ∀ x ∈ S, (∀ j ∈ J, x j = 0) → x = 0 := by
  have hle_n : Module.finrank ℝ S ≤ n := by
    simpa using Submodule.finrank_le S
  suffices ∀ k : ℕ, ∀ T : Finset (Fin n),
      Module.finrank ℝ S + k = T.card →
      (∀ x ∈ S, (∀ j ∈ T, x j = 0) → x = 0) →
      ∃ J : Finset (Fin n), J.card = Module.finrank ℝ S ∧
        ∀ x ∈ S, (∀ j ∈ J, x j = 0) → x = 0 by
    refine this (n - Module.finrank ℝ S) Finset.univ ?_ ?_
    · simp; omega
    · intro x _ hx; ext j; exact hx j (Finset.mem_univ j)
  intro k
  induction k with
  | zero =>
    intro T hcard hT_inj
    exact ⟨T, by omega, hT_inj⟩
  | succ k ih =>
    intro T hcard hT_inj
    obtain ⟨j₀, hj₀T, her_inj⟩ :=
      exists_erase_vanishing_trivial S hT_inj (by omega)
    refine ih (T.erase j₀) ?_ her_inj
    rw [Finset.card_erase_of_mem hj₀T]
    omega

/-- **Subspace codimension hitting bound for three-point cubes**: for any $0 \le \beta \le 1/2$, any
$z, a, c \in \mathbb{R}^n$ with $a_j \ne c_j$, any $q \ge 1 - \beta$, and any subspace $S \le
\mathbb{R}^n$, the probability under `threePointCubeMeasure (Fin n) β` that $(E_{z_j, a_j,
c_j}(\kappa_j))_{j=1}^n \in S$ is at most $q^{n - \mathrm{finrank}\,\mathbb{R}\, S}$. -/
theorem threePointCube_mem_submodule_le_pow_codim {n : ℕ} {β q : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : 2 * β ≤ 1) (hq : 1 - β ≤ q)
    {z a c : Fin n → ℝ} (hne : ∀ j : Fin n, a j ≠ c j)
    (S : Submodule ℝ (Fin n → ℝ)) :
    (threePointCubeMeasure (Fin n) β).real
      {κ : Fin n → Fin 3 | (fun j ↦ threePointEval (z j) (a j) (c j) (κ j)) ∈ S} ≤
      q ^ (n - Module.finrank ℝ S) := by
  classical
  have hq0 : 0 ≤ q := by linarith
  have : IsProbabilityMeasure (threePointLaw β) := isProbabilityMeasure_threePointLaw hβ0 hβ1
  obtain ⟨J, hJ_card, hJ_inj⟩ := exists_pivot_finset_of_submodule S
  let Jc : Finset (Fin n) := Jᶜ
  have hJc_card : Jc.card = n - Module.finrank ℝ S := by
    rw [Finset.card_compl, Fintype.card_fin, hJ_card]
  let mergeFn : (J → Fin 3) × (Jc → Fin 3) ≃ (Fin n → Fin 3) :=
    { toFun := fun p j ↦ if hj : j ∈ J then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_compl.mpr hj⟩
      invFun := fun κ ↦ (fun j ↦ κ j.val, fun j ↦ κ j.val)
      left_inv := fun ⟨p1, p2⟩ ↦ by
        ext ⟨j, hj⟩
        · simp [hj]
        · have hj' : j ∉ J := Finset.mem_compl.mp hj
          simp [hj']
      right_inv := fun κ ↦ by
        ext j; by_cases hj : j ∈ J <;> simp [hj] }
  have hprod_split : ∀ p : (J → Fin 3) × (Jc → Fin 3),
      (∏ j : Fin n, threePointWeight β (mergeFn p j)) =
        (∏ j : J, threePointWeight β (p.1 j)) * (∏ j : Jc, threePointWeight β (p.2 j)) := by
    intro p
    rw [← Finset.prod_compl_mul_prod J (fun j ↦ threePointWeight β (mergeFn p j)), mul_comm]
    congr 1
    · rw [← Finset.prod_coe_sort J]
      refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
      simp [mergeFn, hj]
    · change (∏ j ∈ Jc, threePointWeight β (mergeFn p j)) = _
      rw [← Finset.prod_coe_sort Jc]
      refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
      have hj' : j ∉ J := Finset.mem_compl.mp hj
      simp [mergeFn, hj']
  let ev : (Fin n → Fin 3) → (Fin n → ℝ) := fun κ j ↦ threePointEval (z j) (a j) (c j) (κ j)
  have hcoord_le : ∀ (j : Fin n) (y : ℝ),
      (∑ k : Fin 3, if threePointEval (z j) (a j) (c j) k = y then threePointWeight β k else 0) ≤
        q := by
    intro j y
    have h1 : (∑ k : Fin 3,
        if threePointEval (z j) (a j) (c j) k = y then threePointWeight β k else 0) =
        (threePointLaw β).real {k : Fin 3 | threePointEval (z j) (a j) (c j) k = y} := by
      have hunion : {k : Fin 3 | threePointEval (z j) (a j) (c j) k = y} =
          ⋃ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ threePointEval (z j) (a j) (c j) k = y),
            ({k} : Set (Fin 3)) := by
        ext k; simp
      have hdisj : Set.PairwiseDisjoint
          (↑(Finset.univ.filter fun k : Fin 3 ↦ threePointEval (z j) (a j) (c j) k = y))
          (fun k : Fin 3 ↦ ({k} : Set (Fin 3))) :=
        fun _ _ _ _ hne' ↦ Set.disjoint_singleton.mpr hne'
      rw [hunion, measureReal_biUnion_finset hdisj (fun k _ ↦ measurableSet_singleton k)]
      simp_rw [threePointLaw_real_singleton hβ0 hβ1]
      rw [Finset.sum_filter]
    rw [h1]
    have hm : Measurable (threePointEval (z j) (a j) (c j)) := measurable_of_countable _
    calc
      (threePointLaw β).real {k : Fin 3 | threePointEval (z j) (a j) (c j) k = y}
        ≤ maxPointMassRV (threePointLaw β) (threePointEval (z j) (a j) (c j)) :=
          measureReal_eq_le_maxPointMassRV _ hm.aemeasurable y
      _ ≤ 1 - β := maxPointMassRV_threePointEval_le hβ0 hβ1 (hne j)
      _ ≤ q := hq
  have hslice_Jc : ∀ p1 : J → Fin 3,
      (∑ p2 : Jc → Fin 3,
        if ev (mergeFn (p1, p2)) ∈ S then ∏ j : Jc, threePointWeight β (p2 j) else 0) ≤
      q ^ Jc.card := by
    intro p1
    by_cases hex : ∃ p2₀ : Jc → Fin 3, ev (mergeFn (p1, p2₀)) ∈ S
    · obtain ⟨p2₀, hp2₀⟩ := hex
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin n → ℝ, ev (mergeFn (p1, p2₀)) = x₀ := ⟨_, rfl⟩
      rw [hx₀] at hp2₀
      have hunique : ∀ p2 : Jc → Fin 3, ev (mergeFn (p1, p2)) ∈ S →
          ∀ j : Jc, threePointEval (z j.val) (a j.val) (c j.val) (p2 j) = x₀ j.val := by
        intro p2 hp2 j
        have hdiff_mem : ev (mergeFn (p1, p2)) - x₀ ∈ S := S.sub_mem hp2 hp2₀
        have hvan : ∀ k ∈ J, (ev (mergeFn (p1, p2)) - x₀) k = 0 := fun k hk ↦ by
          rw [← hx₀]
          simp [ev, mergeFn, hk]
        have hzero := hJ_inj _ hdiff_mem hvan
        have hj_eq : ev (mergeFn (p1, p2)) j.val = x₀ j.val :=
          sub_eq_zero.mp (congr_fun hzero j.val)
        have hj_not : j.val ∉ J := Finset.mem_compl.mp j.property
        simpa [ev, mergeFn, hj_not] using hj_eq
      calc
        (∑ p2 : Jc → Fin 3,
            if ev (mergeFn (p1, p2)) ∈ S then ∏ j : Jc, threePointWeight β (p2 j) else 0)
          ≤ ∑ p2 : Jc → Fin 3,
              ∏ j : Jc, if threePointEval (z j.val) (a j.val) (c j.val) (p2 j) = x₀ j.val
                then threePointWeight β (p2 j) else 0 := by
              refine Finset.sum_le_sum fun p2 _ ↦ ?_
              by_cases hmem : ev (mergeFn (p1, p2)) ∈ S
              · simp only [hmem, ↓reduceIte]
                have hall := hunique p2 hmem
                have hprod_eq : (∏ j : Jc,
                    if threePointEval (z j.val) (a j.val) (c j.val) (p2 j) = x₀ j.val
                      then threePointWeight β (p2 j) else 0) =
                    ∏ j : Jc, threePointWeight β (p2 j) :=
                  Finset.prod_congr rfl fun j _ ↦ by simp only [hall j, ↓reduceIte]
                rw [hprod_eq]
              · simp only [hmem, ↓reduceIte]
                exact Finset.prod_nonneg fun j _ ↦ by
                  split_ifs
                  · exact threePointWeight_nonneg hβ0 hβ1 _
                  · exact le_rfl
        _ = ∏ j : Jc, ∑ k : Fin 3,
              if threePointEval (z j.val) (a j.val) (c j.val) k = x₀ j.val
                then threePointWeight β k else 0 :=
              (Fintype.prod_sum (fun (j : Jc) (k : Fin 3) ↦
                if threePointEval (z j.val) (a j.val) (c j.val) k = x₀ j.val
                  then threePointWeight β k else 0)).symm
        _ ≤ ∏ _j : Jc, q := Finset.prod_le_prod₀
              (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ by
                split_ifs
                · exact threePointWeight_nonneg hβ0 hβ1 k
                · exact le_rfl)
              (fun j _ ↦ by convert hcoord_le j.val (x₀ j.val))
        _ = q ^ Jc.card := by simp
    · push Not at hex
      have h0 : (∑ p2 : Jc → Fin 3,
          if ev (mergeFn (p1, p2)) ∈ S then ∏ j : Jc, threePointWeight β (p2 j) else 0) = 0 :=
        Finset.sum_eq_zero fun p2 _ ↦ by simp only [hex p2, ↓reduceIte]
      rw [h0]
      positivity
  rw [threePointCubeMeasure_real_apply_eq_sum hβ0 hβ1, ← hJc_card]
  rw [← Equiv.sum_comp mergeFn]
  have hsum_prod : (∑ p : (J → Fin 3) × (Jc → Fin 3),
      {κ : Fin n → Fin 3 | ev κ ∈ S}.indicator
        (fun κ ↦ ∏ i : Fin n, threePointWeight β (κ i)) (mergeFn p)) =
      ∑ p1 : J → Fin 3, (∏ j : J, threePointWeight β (p1 j)) *
        ∑ p2 : Jc → Fin 3,
          if ev (mergeFn (p1, p2)) ∈ S then ∏ j : Jc, threePointWeight β (p2 j) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p1 _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p2 _ ↦ ?_
    by_cases hmem : ev (mergeFn (p1, p2)) ∈ S
    · have hmem' : mergeFn (p1, p2) ∈ {κ : Fin n → Fin 3 | ev κ ∈ S} := hmem
      rw [Set.indicator_of_mem hmem']
      simp only [hmem, ↓reduceIte]
      exact hprod_split (p1, p2)
    · have hmem' : mergeFn (p1, p2) ∉ {κ : Fin n → Fin 3 | ev κ ∈ S} := hmem
      rw [Set.indicator_of_notMem hmem']
      simp only [hmem, ↓reduceIte, mul_zero]
  rw [hsum_prod]
  have hp1_sum_one : (∑ p1 : J → Fin 3, ∏ j : J, threePointWeight β (p1 j)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : J) (k : Fin 3) ↦ threePointWeight β k)]
    simp [sum_threePointWeight]
  calc
    (∑ p1 : J → Fin 3, (∏ j : J, threePointWeight β (p1 j)) *
        ∑ p2 : Jc → Fin 3,
          if ev (mergeFn (p1, p2)) ∈ S then ∏ j : Jc, threePointWeight β (p2 j) else 0)
      ≤ ∑ p1 : J → Fin 3, (∏ j : J, threePointWeight β (p1 j)) * q ^ Jc.card :=
        Finset.sum_le_sum fun p1 _ ↦ mul_le_mul_of_nonneg_left (hslice_Jc p1)
          (Finset.prod_nonneg fun j _ ↦ threePointWeight_nonneg hβ0 hβ1 _)
    _ = (∑ p1 : J → Fin 3, ∏ j : J, threePointWeight β (p1 j)) * q ^ Jc.card :=
        (Finset.sum_mul _ _ _).symm
    _ = q ^ Jc.card := by rw [hp1_sum_one, one_mul]

end PivotCodimension

/-! ### Coupled Hybrid Row Space, Resampling Identities, and Sequential Exposure -/

section CoupledHybridSpace

/-- Configuration space for $n$ rows of `Fin n → Fin 3`. -/
abbrev RowCube (n : ℕ) := Fin n → (Fin n → Fin 3)

/-- Coupled weight of a pair $(\omega_W, \omega_X) \in \mathrm{RowCube}\,n \times
\mathrm{RowCube}\,n$ under laziness parameters $(\alpha, \alpha_0)$. -/
def coupledWeight {n : ℕ} (α α₀ : ℝ) (ω : RowCube n × RowCube n) : ℝ :=
  (∏ i : Fin n, ∏ j : Fin n, threePointWeight α (ω.1 i j)) *
    (∏ i : Fin n, ∏ j : Fin n, threePointWeight α₀ (ω.2 i j))

/-- Definitional unfolding of `ProbabilityTheory.coupledWeight`. -/
lemma coupledWeight_def {n : ℕ} (α α₀ : ℝ) :
    coupledWeight α α₀ = fun ω : RowCube n × RowCube n ↦
      (∏ i : Fin n, ∏ j : Fin n, threePointWeight α (ω.1 i j)) *
        (∏ i : Fin n, ∏ j : Fin n, threePointWeight α₀ (ω.2 i j)) := rfl

lemma coupledWeight_nonneg {n : ℕ} {α α₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (hα₀0 : 0 ≤ α₀) (hα₀1 : 2 * α₀ ≤ 1)
    (ω : RowCube n × RowCube n) :
    0 ≤ coupledWeight α α₀ ω :=
  mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ threePointWeight_nonneg hα0 hα1 _)
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      threePointWeight_nonneg hα₀0 hα₀1 _)

lemma sum_rowCube_weight (n : ℕ) (β : ℝ) :
    (∑ u : RowCube n, ∏ i : Fin n, ∏ j : Fin n, threePointWeight β (u i j)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (κ : Fin n → Fin 3) ↦
    ∏ j : Fin n, threePointWeight β (κ j))]
  have h1 : (∑ κ : Fin n → Fin 3, ∏ j : Fin n, threePointWeight β (κ j)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (k : Fin 3) ↦ threePointWeight β k)]
    simp [sum_threePointWeight]
  simp [h1]

lemma sum_coupledWeight (n : ℕ) (α α₀ : ℝ) :
    (∑ ω : RowCube n × RowCube n, coupledWeight α α₀ ω) = 1 := by
  unfold coupledWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_rowCube_weight, mul_one]
  exact sum_rowCube_weight n α

/-- Real expectation of an indicator event on the coupled finite space. -/
noncomputable def coupledProb {n : ℕ} (α α₀ : ℝ)
    (E : Set (RowCube n × RowCube n)) : ℝ :=
  ∑ ω : RowCube n × RowCube n, E.indicator (coupledWeight α α₀) ω

/-- Definitional unfolding of `ProbabilityTheory.coupledProb`. -/
lemma coupledProb_def {n : ℕ} (α α₀ : ℝ) (E : Set (RowCube n × RowCube n)) :
    coupledProb α α₀ E = ∑ ω : RowCube n × RowCube n, E.indicator (coupledWeight α α₀) ω := rfl

/-- The coupled probability of the empty event is `0`. -/
@[simp]
lemma coupledProb_empty (n : ℕ) (α α₀ : ℝ) :
    coupledProb α α₀ (∅ : Set (RowCube n × RowCube n)) = 0 := by
  simp [coupledProb_def]

lemma coupledProb_le_one {n : ℕ} {α α₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (hα₀0 : 0 ≤ α₀) (hα₀1 : 2 * α₀ ≤ 1)
    (E : Set (RowCube n × RowCube n)) :
    coupledProb α α₀ E ≤ 1 := by
  classical
  calc
    coupledProb α α₀ E
      ≤ ∑ ω : RowCube n × RowCube n, coupledWeight α α₀ ω := by
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        by_cases h : ω ∈ E
        · simp [h]
        · simp [h, coupledWeight_nonneg hα0 hα1 hα₀0 hα₀1 ω]
    _ = 1 := sum_coupledWeight n α α₀

lemma coupledProb_mono {n : ℕ} {α α₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (hα₀0 : 0 ≤ α₀) (hα₀1 : 2 * α₀ ≤ 1)
    {E₁ E₂ : Set (RowCube n × RowCube n)} (hsub : E₁ ⊆ E₂) :
    coupledProb α α₀ E₁ ≤ coupledProb α α₀ E₂ := by
  classical
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h1 : ω ∈ E₁
  · have h2 : ω ∈ E₂ := hsub h1
    simp [h1, h2]
  · by_cases h2 : ω ∈ E₂
    · simp [h1, h2, coupledWeight_nonneg hα0 hα1 hα₀0 hα₀1 ω]
    · simp [h1, h2]

lemma coupledProb_union_le {n : ℕ} {α α₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (hα₀0 : 0 ≤ α₀) (hα₀1 : 2 * α₀ ≤ 1)
    (E₁ E₂ : Set (RowCube n × RowCube n)) :
    coupledProb α α₀ (E₁ ∪ E₂) ≤ coupledProb α α₀ E₁ + coupledProb α α₀ E₂ := by
  classical
  unfold coupledProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  have hw := coupledWeight_nonneg hα0 hα1 hα₀0 hα₀1 ω
  by_cases h1 : ω ∈ E₁ <;> by_cases h2 : ω ∈ E₂ <;> simp [h1, h2, hw]

/-- Resampling identity in row slot `i₀` of `ω.2` (`X`-component). -/
lemma sum_coupledWeight_resample_snd {n : ℕ} {α α₀ : ℝ}
    (hα₀0 : 0 ≤ α₀) (hα₀1 : 2 * α₀ ≤ 1) (i₀ : Fin n)
    (F : RowCube n × RowCube n → ℝ) :
    (∑ ω : RowCube n × RowCube n, coupledWeight α α₀ ω * F ω) =
      ∑ ω : RowCube n × RowCube n, coupledWeight α α₀ ω *
        ∑ κ : Fin n → Fin 3,
          (threePointCubeMeasure (Fin n) α₀).real {κ} *
            F (ω.1, Function.update ω.2 i₀ κ) := by
  have hrow_resample : ∀ (u₁ : RowCube n) (G : RowCube n → ℝ),
      (∑ u₂ : RowCube n, (∏ i : Fin n, ∏ j : Fin n, threePointWeight α₀ (u₂ i j)) * G u₂) =
        ∑ u₂ : RowCube n, (∏ i : Fin n, ∏ j : Fin n, threePointWeight α₀ (u₂ i j)) *
          ∑ κ : Fin n → Fin 3, (∏ j : Fin n, threePointWeight α₀ (κ j)) *
            G (Function.update u₂ i₀ κ) := by
    intro u₁ G
    let splitEqv : ({i : Fin n // i ≠ i₀} → (Fin n → Fin 3)) × (Fin n → Fin 3) ≃ RowCube n :=
      { toFun := fun p i ↦ if h : i = i₀ then p.2 else p.1 ⟨i, h⟩
        invFun := fun u ↦ (fun i ↦ u i.val, u i₀)
        left_inv := fun ⟨p1, p2⟩ ↦ by
          ext i
          · simp [i.property]
          · simp
        right_inv := fun u ↦ by
          ext i; by_cases h : i = i₀ <;> simp [h] }
    have hprod_eq : ∀ p,
        (∏ i : Fin n, ∏ j : Fin n, threePointWeight α₀ (splitEqv p i j)) =
          (∏ i : {i : Fin n // i ≠ i₀}, ∏ j : Fin n, threePointWeight α₀ (p.1 i j)) *
            (∏ j : Fin n, threePointWeight α₀ (p.2 j)) := by
      intro p
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      · have herase : Finset.univ.erase i₀ =
            Finset.univ.map
              (⟨Subtype.val, Subtype.val_injective⟩ : {i : Fin n // i ≠ i₀} ↪ Fin n) := by
          ext i; simp [ne_comm]
        rw [herase, Finset.prod_map]
        refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
        simp [splitEqv, hi]
      · simp [splitEqv]
    have hupd_eq : ∀ p κ, Function.update (splitEqv p) i₀ κ = splitEqv (p.1, κ) := by
      intro p κ; ext i; by_cases h : i = i₀ <;> simp [splitEqv, Function.update, h]
    have hsum_κ_one : (∑ κ : Fin n → Fin 3, ∏ j : Fin n, threePointWeight α₀ (κ j)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (k : Fin 3) ↦ threePointWeight α₀ k)]
      simp [sum_threePointWeight]
    rw [← Equiv.sum_comp splitEqv, ← Equiv.sum_comp splitEqv,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p1 _ ↦ ?_
    simp_rw [hprod_eq, hupd_eq]
    have hlhs : (∑ x : Fin n → Fin 3,
        ((∏ i, ∏ j, threePointWeight α₀ (p1 i j)) * ∏ j, threePointWeight α₀ (x j)) *
          G (splitEqv (p1, x))) =
        (∏ i, ∏ j, threePointWeight α₀ (p1 i j)) *
          ∑ κ : Fin n → Fin 3, (∏ j, threePointWeight α₀ (κ j)) * G (splitEqv (p1, κ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ by ring
    have hrhs : (∑ x : Fin n → Fin 3,
        ((∏ i, ∏ j, threePointWeight α₀ (p1 i j)) * ∏ j, threePointWeight α₀ (x j)) *
          ∑ κ : Fin n → Fin 3, (∏ j, threePointWeight α₀ (κ j)) * G (splitEqv (p1, κ))) =
        (∏ i, ∏ j, threePointWeight α₀ (p1 i j)) *
          (∑ x : Fin n → Fin 3, ∏ j, threePointWeight α₀ (x j)) *
          ∑ κ : Fin n → Fin 3, (∏ j, threePointWeight α₀ (κ j)) * G (splitEqv (p1, κ)) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hlhs, hrhs, hsum_κ_one, mul_one]
  simp_rw [threePointCubeMeasure_real_singleton hα₀0 hα₀1]
  unfold coupledWeight
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hrow_resample u₁ (fun u₂ ↦ F (u₁, u₂))]

/-- Resampling identity in row slot `i₀` of `ω.1` (`W`-component). -/
lemma sum_coupledWeight_resample_fst {n : ℕ} {α α₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (i₀ : Fin n)
    (F : RowCube n × RowCube n → ℝ) :
    (∑ ω : RowCube n × RowCube n, coupledWeight α α₀ ω * F ω) =
      ∑ ω : RowCube n × RowCube n, coupledWeight α α₀ ω *
        ∑ κ : Fin n → Fin 3,
          (threePointCubeMeasure (Fin n) α).real {κ} *
            F (Function.update ω.1 i₀ κ, ω.2) := by
  let swapEqv : RowCube n × RowCube n ≃ RowCube n × RowCube n := Equiv.prodComm _ _
  have hcw : ∀ ω, coupledWeight α α₀ (swapEqv ω) = coupledWeight α₀ α ω := fun ω ↦
    mul_comm _ _
  rw [← Equiv.sum_comp swapEqv]
  conv_rhs => rw [← Equiv.sum_comp swapEqv]
  simp_rw [hcw]
  simpa [swapEqv] using sum_coupledWeight_resample_snd hα0 hα1 i₀ (fun ω ↦ F (swapEqv ω))

/-- Hybrid row vector at row `i`: uses lazy symmetric steps when `i ∈ W_set` and original shifted
steps otherwise. -/
def hybridRowVec {n : ℕ} (Z A C : Matrix (Fin n) (Fin n) ℝ)
    (W_set : Finset (Fin n)) (ω : RowCube n × RowCube n) (i : Fin n) : Fin n → ℝ :=
  if i ∈ W_set then
    fun j ↦ threePointEval 0 (-(C i j - A i j)) (C i j - A i j) (ω.1 i j)
  else
    fun j ↦ threePointEval (Z i j) (A i j) (C i j) (ω.2 i j)

/-- Definitional unfolding of `ProbabilityTheory.hybridRowVec`. -/
lemma hybridRowVec_def {n : ℕ} (Z A C : Matrix (Fin n) (Fin n) ℝ)
    (W_set : Finset (Fin n)) (ω : RowCube n × RowCube n) (i : Fin n) :
    hybridRowVec Z A C W_set ω i =
      if i ∈ W_set then
        fun j ↦ threePointEval 0 (-(C i j - A i j)) (C i j - A i j) (ω.1 i j)
      else
        fun j ↦ threePointEval (Z i j) (A i j) (C i j) (ω.2 i j) := rfl

lemma hybridRowVec_update_snd_of_ne {n : ℕ} (Z A C : Matrix (Fin n) (Fin n) ℝ)
    (W_set : Finset (Fin n)) (ω : RowCube n × RowCube n) {i i₀ : Fin n} (hne : i ≠ i₀)
    (κ : Fin n → Fin 3) :
    hybridRowVec Z A C W_set (ω.1, Function.update ω.2 i₀ κ) i =
      hybridRowVec Z A C W_set ω i := by
  simp [hybridRowVec, Function.update_of_ne hne]

lemma hybridRowVec_update_fst_of_notMem {n : ℕ} (Z A C : Matrix (Fin n) (Fin n) ℝ)
    (W_set : Finset (Fin n)) (ω : RowCube n × RowCube n) {i i₀ : Fin n} (hi₀ : i₀ ∉ W_set)
    (κ : Fin n → Fin 3) :
    hybridRowVec Z A C W_set (Function.update ω.1 i₀ κ, ω.2) i =
      hybridRowVec Z A C W_set ω i := by
  by_cases hi : i ∈ W_set
  · have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
    simp [hybridRowVec, hi, Function.update_of_ne hne]
  · simp [hybridRowVec, hi]

/-- Conditional hitting bound when resampling row `i₀ ∉ I'` against a subspace `S(ω)` determined by
rows in `I'`. -/
lemma coupledProb_mem_subspace_snd_le {n : ℕ} {α α₀ q : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (hα₀0 : 0 ≤ α₀) (hα₀1 : 2 * α₀ ≤ 1) (hq : 1 - α₀ ≤ q)
    {Z A C : Matrix (Fin n) (Fin n) ℝ} (hAC : ∀ i j : Fin n, A i j < C i j)
    {i₀ : Fin n} {E : Set (RowCube n × RowCube n)}
    (hE_inv : ∀ ω κ, (ω.1, Function.update ω.2 i₀ κ) ∈ E ↔ ω ∈ E)
    (S : RowCube n × RowCube n → Submodule ℝ (Fin n → ℝ))
    (hS_inv : ∀ ω κ, S (ω.1, Function.update ω.2 i₀ κ) = S ω)
    {c_codim : ℕ} (hcodim : ∀ ω ∈ E, c_codim ≤ n - Module.finrank ℝ (S ω)) :
    coupledProb α α₀ {ω | ω ∈ E ∧
      (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (ω.2 i₀ j)) ∈ S ω} ≤
      q ^ c_codim * coupledProb α α₀ E := by
  classical
  have hq0 : 0 ≤ q := by linarith
  have hq_le1_or : ∀ ω ∈ E,
      (threePointCubeMeasure (Fin n) α₀).real
        {κ : Fin n → Fin 3 |
          (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (κ j)) ∈ S ω} ≤ q ^ c_codim := by
    intro ω hω
    by_cases hq1 : q ≤ 1
    · calc
        (threePointCubeMeasure (Fin n) α₀).real
            {κ : Fin n → Fin 3 |
              (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (κ j)) ∈ S ω}
          ≤ q ^ (n - Module.finrank ℝ (S ω)) :=
            threePointCube_mem_submodule_le_pow_codim hα₀0 hα₀1 hq
              (fun j ↦ (hAC i₀ j).ne) (S ω)
        _ ≤ q ^ c_codim := pow_le_pow_of_le_one hq0 hq1 (hcodim ω hω)
    · push Not at hq1
      have : IsProbabilityMeasure (threePointCubeMeasure (Fin n) α₀) :=
        isProbabilityMeasure_threePointCubeMeasure (Fin n) hα₀0 hα₀1
      calc
        (threePointCubeMeasure (Fin n) α₀).real
            {κ : Fin n → Fin 3 |
              (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (κ j)) ∈ S ω}
          ≤ 1 := measureReal_le_one
        _ ≤ q ^ c_codim := one_le_pow₀ hq1.le
  let F : RowCube n × RowCube n → ℝ := fun ω ↦
    if ω ∈ E ∧ (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (ω.2 i₀ j)) ∈ S ω then 1 else 0
  have hlhs_eq : coupledProb α α₀ {ω | ω ∈ E ∧
      (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (ω.2 i₀ j)) ∈ S ω} =
      ∑ ω, coupledWeight α α₀ ω * F ω := by
    unfold coupledProb
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : ω ∈ E ∧ (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (ω.2 i₀ j)) ∈ S ω <;>
      simp [F, h]
  rw [hlhs_eq, sum_coupledWeight_resample_snd hα₀0 hα₀1 i₀ F]
  have hinner_le : ∀ ω : RowCube n × RowCube n,
      (∑ κ : Fin n → Fin 3, (threePointCubeMeasure (Fin n) α₀).real {κ} *
        F (ω.1, Function.update ω.2 i₀ κ)) ≤
        q ^ c_codim * E.indicator 1 ω := by
    intro ω
    by_cases hωE : ω ∈ E
    · have hsum_eq : (∑ κ : Fin n → Fin 3, (threePointCubeMeasure (Fin n) α₀).real {κ} *
          F (ω.1, Function.update ω.2 i₀ κ)) =
          (threePointCubeMeasure (Fin n) α₀).real
            {κ : Fin n → Fin 3 |
              (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (κ j)) ∈ S ω} := by
        rw [threePointCubeMeasure_real_apply_eq_sum hα₀0 hα₀1]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [threePointCubeMeasure_real_singleton hα₀0 hα₀1]
        have hE' : (ω.1, Function.update ω.2 i₀ κ) ∈ E := (hE_inv ω κ).mpr hωE
        have hS' : S (ω.1, Function.update ω.2 i₀ κ) = S ω := hS_inv ω κ
        by_cases hmem : (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (κ j)) ∈ S ω <;>
          simp [F, hE', hS', hmem]
      rw [hsum_eq, Set.indicator_of_mem hωE, Pi.one_apply, mul_one]
      exact hq_le1_or ω hωE
    · have h0 : (∑ κ : Fin n → Fin 3, (threePointCubeMeasure (Fin n) α₀).real {κ} *
          F (ω.1, Function.update ω.2 i₀ κ)) = 0 := by
        refine Finset.sum_eq_zero fun κ _ ↦ ?_
        have hnot : (ω.1, Function.update ω.2 i₀ κ) ∉ E := fun h ↦ hωE ((hE_inv ω κ).mp h)
        simp [F, hnot]
      rw [h0, Set.indicator_of_notMem hωE, mul_zero]
  calc
    (∑ ω, coupledWeight α α₀ ω *
        ∑ κ, (threePointCubeMeasure (Fin n) α₀).real {κ} * F (ω.1, Function.update ω.2 i₀ κ))
      ≤ ∑ ω, coupledWeight α α₀ ω * (q ^ c_codim * E.indicator 1 ω) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hinner_le ω)
          (coupledWeight_nonneg hα0 hα1 hα₀0 hα₀1 ω)
    _ = q ^ c_codim * coupledProb α α₀ E := by
        unfold coupledProb
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases h : ω ∈ E
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply]
          ring
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
          ring

/-- Symmetric version of `coupledProb_mem_subspace_snd_le` for resampling `ω.1 i₀` (`W`-slot). -/
lemma coupledProb_mem_subspace_fst_le {n : ℕ} {α α₀ q : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (hα₀0 : 0 ≤ α₀) (hα₀1 : 2 * α₀ ≤ 1) (hq : 1 - α ≤ q)
    {A C : Matrix (Fin n) (Fin n) ℝ} (hAC : ∀ i j : Fin n, A i j < C i j)
    {i₀ : Fin n} {E : Set (RowCube n × RowCube n)}
    (hE_inv : ∀ ω κ, (Function.update ω.1 i₀ κ, ω.2) ∈ E ↔ ω ∈ E)
    (S : RowCube n × RowCube n → Submodule ℝ (Fin n → ℝ))
    (hS_inv : ∀ ω κ, S (Function.update ω.1 i₀ κ, ω.2) = S ω)
    {c_codim : ℕ} (hcodim : ∀ ω ∈ E, c_codim ≤ n - Module.finrank ℝ (S ω)) :
    coupledProb α α₀ {ω | ω ∈ E ∧
      (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (ω.1 i₀ j)) ∈ S ω} ≤
      q ^ c_codim * coupledProb α α₀ E := by
  let swapEqv : RowCube n × RowCube n ≃ RowCube n × RowCube n := Equiv.prodComm _ _
  let E' : Set (RowCube n × RowCube n) := swapEqv ⁻¹' E
  let S' : RowCube n × RowCube n → Submodule ℝ (Fin n → ℝ) := fun ω ↦ S (swapEqv ω)
  have hprob_swap : ∀ U : Set (RowCube n × RowCube n),
      coupledProb α α₀ U = coupledProb α₀ α (swapEqv ⁻¹' U) := fun U ↦ by
    unfold coupledProb
    rw [← Equiv.sum_comp swapEqv]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : swapEqv ω ∈ U
    · have h' : ω ∈ swapEqv ⁻¹' U := h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
      exact mul_comm _ _
    · have h' : ω ∉ swapEqv ⁻¹' U := h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [hprob_swap, hprob_swap E]
  have hAC' : ∀ i j : Fin n, -(C i j - A i j) < C i j - A i j := fun i j ↦ by
    have := hAC i j; linarith
  exact coupledProb_mem_subspace_snd_le (Z := 0) hα₀0 hα₀1 hα0 hα1 hq hAC'
    (E := E') (fun ω κ ↦ hE_inv (swapEqv ω) κ) S' (fun ω κ ↦ hS_inv (swapEqv ω) κ)
    (fun ω hω ↦ hcodim (swapEqv ω) hω)

end CoupledHybridSpace

/-! ### Linear Dependence Decomposition and Odlyzko Sparse-Orthogonal Bound -/

section OdlyzkoAndStopping

lemma not_linearIndependent_insert_imp {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} {I' : Finset (Fin n)} {i₀ : Fin n} (hi₀ : i₀ ∉ I')
    (f : Fin n → V)
    (hdep : ¬ LinearIndependent ℝ (fun i : ↥(insert i₀ I') ↦ f i.val)) :
    ¬ LinearIndependent ℝ (fun i : ↥I' ↦ f i.val) ∨
      (LinearIndependent ℝ (fun i : ↥I' ↦ f i.val) ∧
        f i₀ ∈ Submodule.span ℝ (Set.range fun i : ↥I' ↦ f i.val)) := by
  classical
  by_cases hli : LinearIndependent ℝ (fun i : ↥I' ↦ f i.val)
  · right
    refine ⟨hli, ?_⟩
    by_contra hnot_mem
    apply hdep
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let i₀' : ↥(insert i₀ I') := ⟨i₀, Finset.mem_insert_self i₀ I'⟩
    let emb : ↥I' ↪ ↥(insert i₀ I') :=
      ⟨fun i ↦ ⟨i.val, Finset.mem_insert_of_mem i.property⟩,
        fun a b h ↦ Subtype.ext (congr_arg (Subtype.val : ↥(insert i₀ I') → Fin n) h)⟩
    have hsplit : (∑ i : ↥(insert i₀ I'), c i • f i.val) =
        c i₀' • f i₀ + ∑ i : ↥I', c (emb i) • f i.val := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀')]
      congr 1
      have herase : Finset.univ.erase i₀' = Finset.univ.map emb := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map]
        constructor
        · intro hne
          rcases Finset.mem_insert.mp hx with rfl | hxI'
          · exact absurd rfl hne
          · exact ⟨⟨x, hxI'⟩, trivial, rfl⟩
        · rintro ⟨⟨y, hy⟩, _, hyeq⟩ hxeq
          have hyx : y = x := congr_arg (Subtype.val : ↥(insert i₀ I') → Fin n) hyeq
          have hxi₀ : x = i₀ := congr_arg (Subtype.val : ↥(insert i₀ I') → Fin n) hxeq
          exact hi₀ (hxi₀ ▸ hyx ▸ hy)
      rw [herase, Finset.sum_map]
      rfl
    rw [hsplit] at hc
    have hc0 : c i₀' = 0 := by
      by_contra hne0
      apply hnot_mem
      have hfi₀ : f i₀ = ∑ i : ↥I', (-(c i₀')⁻¹ * c (emb i)) • f i.val := by
        have h1 : c i₀' • f i₀ = - ∑ i : ↥I', c (emb i) • f i.val :=
          eq_neg_of_add_eq_zero_left hc
        have h2 := congr_arg (fun v ↦ (c i₀')⁻¹ • v) h1
        simp only [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_neg, Finset.smul_sum] at h2
        rw [h2, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← neg_smul, neg_mul]
      rw [hfi₀]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [hc0, zero_smul, zero_add] at hc
    have hli_zero := (Fintype.linearIndependent_iff.mp hli) (fun i : ↥I' ↦ c (emb i)) hc
    rintro ⟨i, hi⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hc0
    · exact hli_zero ⟨i, hi'⟩
  · exact Or.inl hli

lemma linearIndependent_insert_notMem_imp {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} {I' : Finset (Fin n)} {i₀ : Fin n} (hi₀ : i₀ ∉ I')
    (f : Fin n → V)
    (hmem : f i₀ ∈ Submodule.span ℝ (Set.range fun i : ↥I' ↦ f i.val)) :
    ¬ LinearIndependent ℝ (fun i : ↥(insert i₀ I') ↦ f i.val) := by
  classical
  intro hli
  rw [linearIndependent_iff_notMem_span] at hli
  apply hli ⟨i₀, Finset.mem_insert_self i₀ I'⟩
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  have hii₀ : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
  refine ⟨⟨i, Finset.mem_insert_of_mem hi⟩, ?_, rfl⟩
  simp [hii₀]

private lemma coupledProb_finset_biUnion_le {n : ℕ} {α α₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (hα₀0 : 0 ≤ α₀) (hα₀1 : 2 * α₀ ≤ 1)
    {ι : Type*} (s : Finset ι) (E : ι → Set (RowCube n × RowCube n)) :
    coupledProb α α₀ (⋃ x ∈ s, E x) ≤ ∑ x ∈ s, coupledProb α α₀ (E x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [coupledProb]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (coupledProb_union_le hα0 hα1 hα₀0 hα₀1 _ _).trans (add_le_add_right ih _)

private lemma card_powerset_lt_le {α : Type*} [Fintype α] {s₀ : ℕ}
    (hcard : 1 ≤ Fintype.card α) :
    ((Finset.univ : Finset α).powerset.filter (fun T ↦ T.card < s₀)).card ≤
      s₀ * (Fintype.card α) ^ s₀ := by
  classical
  have hpart : ((Finset.univ : Finset α).powerset.filter (fun T ↦ T.card < s₀)) =
      (Finset.range s₀).biUnion (fun k ↦ (Finset.univ : Finset α).powersetCard k) := by
    ext T
    simp
  rw [hpart]
  calc
    ((Finset.range s₀).biUnion (fun k ↦ (Finset.univ : Finset α).powersetCard k)).card
      ≤ ∑ k ∈ Finset.range s₀, ((Finset.univ : Finset α).powersetCard k).card :=
        Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range s₀, (Fintype.card α).choose k := by
        simp [Finset.card_powersetCard]
    _ ≤ ∑ _k ∈ Finset.range s₀, (Fintype.card α) ^ s₀ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hlt : k ≤ s₀ := (Finset.mem_range.mp hk).le
        exact (Nat.choose_le_pow (Fintype.card α) k).trans (Nat.pow_le_pow_right hcard hlt)
    _ = s₀ * (Fintype.card α) ^ s₀ := by simp

/-- Greedy independent step indices of a finite sequence in a module. -/
private noncomputable def greedyPivotSteps {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m' : ℕ} (u : Fin m' → V) : Finset (Fin m') := by
  classical
  exact Finset.univ.filter fun t : Fin m' ↦
    u t ∉ Submodule.span ℝ (u '' {s : Fin m' | s < t})

private lemma linearIndependent_greedyPivotSteps {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m' : ℕ} (u : Fin m' → V) :
    LinearIndependent ℝ (fun g : ↥(greedyPivotSteps u) ↦ u g.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot
  push Not at hnot
  let suppC : Finset ↥(greedyPivotSteps u) := Finset.univ.filter (fun g ↦ c g ≠ 0)
  obtain ⟨g₀, hg₀⟩ := hnot
  have hne : suppC.Nonempty := ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ g₀, hg₀⟩⟩
  let g_max : ↥(greedyPivotSteps u) := suppC.max' hne
  have hg_max_mem : g_max ∈ suppC := Finset.max'_mem suppC hne
  have hcg_ne : c g_max ≠ 0 := (Finset.mem_filter.mp hg_max_mem).2
  have hsum_supp : (∑ g ∈ suppC, c g • u g.val) = 0 := by
    rw [← hc]
    refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_
    have hc0 : c g = 0 := by simpa [suppC] using hg
    simp [hc0]
  rw [← Finset.add_sum_erase suppC _ hg_max_mem] at hsum_supp
  have hu_eq : u g_max.val = ∑ g ∈ suppC.erase g_max, (- (c g_max)⁻¹ * c g) • u g.val := by
    have h1 : c g_max • u g_max.val = - ∑ g ∈ suppC.erase g_max, c g • u g.val :=
      eq_neg_of_add_eq_zero_left hsum_supp
    have h2 := congr_arg (fun v ↦ (c g_max)⁻¹ • v) h1
    simp only [smul_smul, inv_mul_cancel₀ hcg_ne, one_smul, smul_neg, Finset.smul_sum] at h2
    rw [h2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← neg_smul, neg_mul]
  have hu_mem : u g_max.val ∈ Submodule.span ℝ (u '' {s : Fin m' | s < g_max.val}) := by
    rw [hu_eq]
    refine Submodule.sum_mem _ fun g hg ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    obtain ⟨hg_ne, hg_supp⟩ := Finset.mem_erase.mp hg
    have hle : g ≤ g_max := Finset.le_max' suppC g hg_supp
    have hlt : g.val < g_max.val := lt_of_le_of_ne hle fun h ↦ hg_ne (Subtype.ext h)
    exact ⟨g.val, hlt, rfl⟩
  have hnot_mem : u g_max.val ∉ Submodule.span ℝ (u '' {s : Fin m' | s < g_max.val}) :=
    (Finset.mem_filter.mp g_max.property).2
  exact hnot_mem hu_mem

private def resLinearMap {n : ℕ} (T : Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (T → ℝ) where
  toFun x j := x j.val
  map_add' _ _ := rfl
  map_smul' c x := by ext j; simp

private lemma codim_comap_restrict_ge_one {n : ℕ} (T : Finset (Fin n))
    (U : Submodule ℝ (T → ℝ)) (hU_lt : Module.finrank ℝ U < T.card) :
    1 ≤ n - Module.finrank ℝ (U.comap (resLinearMap T)) := by
  classical
  have hres_surj : Function.Surjective (resLinearMap T) := fun y ↦
    ⟨fun j ↦ if hj : j ∈ T then y ⟨j, hj⟩ else 0, by ext ⟨j, hj⟩; simp [resLinearMap, hj]⟩
  have hrange_res : LinearMap.range (resLinearMap T) = ⊤ := LinearMap.range_eq_top.mpr hres_surj
  have hrn_full := LinearMap.finrank_range_add_finrank_ker (resLinearMap T)
  rw [hrange_res, finrank_top, Module.finrank_pi, Fintype.card_coe,
    Module.finrank_pi, Fintype.card_fin] at hrn_full
  let fU : ↥(U.comap (resLinearMap T)) →ₗ[ℝ] U :=
    { toFun := fun x ↦ ⟨resLinearMap T x.val, x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by ext j; rfl }
  have hfU_surj : Function.Surjective fU := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := hres_surj y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hker_le :
      Module.finrank ℝ (LinearMap.ker fU) ≤ Module.finrank ℝ (LinearMap.ker (resLinearMap T)) := by
    let incl : ↥(LinearMap.ker fU) →ₗ[ℝ] ↥(LinearMap.ker (resLinearMap T)) :=
      { toFun := fun x ↦ ⟨x.val.val, by
          have hx0 : fU x.val = 0 := x.property
          exact congr_arg (Subtype.val : U → (T → ℝ)) hx0⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ by ext j; rfl }
    have hinj : Function.Injective incl := fun x y h ↦
      Subtype.ext (Subtype.ext
        (congr_arg (Subtype.val : ↥(LinearMap.ker (resLinearMap T)) → (Fin n → ℝ)) h))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hrn_U := LinearMap.finrank_range_add_finrank_ker fU
  rw [LinearMap.range_eq_top.mpr hfU_surj, finrank_top] at hrn_U
  omega

/-- **Odlyzko sparse-orthogonal bound**: on any row subset $I' \subseteq \mathrm{Fin}\, n$ of size
$m' \ge s_0$ ($n \ge 1$), the coupled probability that the span of `hybridRowVec` over $I'$ admits
a nonzero orthogonal vector with fewer than $s_0$ nonzero coordinates is at most
$s_0^2 \, n^{2 s_0} \, q_{\max}^{m' - s_0}$. -/
lemma coupledProb_exists_sparse_orth_le {n s₀ : ℕ} (hn1 : 1 ≤ n) (hs₀ : 1 ≤ s₀)
    {α α₀ qMax : ℝ} (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (hα₀0 : 0 ≤ α₀) (hα₀1 : 2 * α₀ ≤ 1)
    (hqW : 1 - α ≤ qMax) (hqX : 1 - α₀ ≤ qMax) (hq1 : qMax ≤ 1)
    {Z A C : Matrix (Fin n) (Fin n) ℝ} (hAC : ∀ i j : Fin n, A i j < C i j)
    (W_set : Finset (Fin n)) {I' : Finset (Fin n)} (hm' : s₀ ≤ I'.card) :
    coupledProb α α₀
      {ω | ∃ w : Fin n → ℝ, w ≠ 0 ∧
        (Finset.univ.filter fun j : Fin n ↦ w j ≠ 0).card < s₀ ∧
        ∀ i ∈ I', ∑ j : Fin n, w j * hybridRowVec Z A C W_set ω i j = 0} ≤
      (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀) * qMax ^ (I'.card - s₀) := by
  classical
  have hq0 : 0 ≤ qMax := by linarith
  let m' : ℕ := I'.card
  let eqvI : Fin m' ≃ ↥I' := I'.equivFin.symm
  let TFam : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powerset.filter (fun T ↦ T.card < s₀)
  let GFam : Finset (Finset (Fin m')) :=
    (Finset.univ : Finset (Fin m')).powerset.filter (fun G ↦ G.card < s₀)
  let prefSpan : (T : Finset (Fin n)) → Fin m' → RowCube n × RowCube n → Submodule ℝ (T → ℝ) :=
    fun T t ω ↦ Submodule.span ℝ
      ((fun s : Fin m' ↦ resLinearMap T (hybridRowVec Z A C W_set ω (eqvI s).val)) '' {s | s < t})
  let pairEvent : Finset (Fin n) × Finset (Fin m') → Set (RowCube n × RowCube n) := fun ⟨T, G⟩ ↦
    {ω | ∀ t : Fin m', t ∉ G →
      Module.finrank ℝ (prefSpan T t ω) < T.card ∧
        hybridRowVec Z A C W_set ω (eqvI t).val ∈ (prefSpan T t ω).comap (resLinearMap T)}
  -- 1. Every sparse-orthogonal witness lands in `pairEvent (T, G)` for some `(T, G) ∈ TFam ×ˢ GFam`
  have hsub_union :
      {ω | ∃ w : Fin n → ℝ, w ≠ 0 ∧
        (Finset.univ.filter fun j : Fin n ↦ w j ≠ 0).card < s₀ ∧
        ∀ i ∈ I', ∑ j : Fin n, w j * hybridRowVec Z A C W_set ω i j = 0} ⊆
      ⋃ p ∈ TFam ×ˢ GFam, pairEvent p := by
    rintro ω ⟨w, hw_ne, hw_card, hw_orth⟩
    let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ w j ≠ 0
    have hT_mem : T ∈ TFam := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hw_card⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, w j₀ ≠ 0 := Function.ne_iff.mp hw_ne
    have hj₀T : j₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
    let wForm : (T → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u : T → ℝ ↦ ∑ j : T, w j.val * u j
        map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          change (∑ j : T, w j.val * (c * x j)) = c * ∑ j : T, w j.val * x j
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
    let Hw : Submodule ℝ (T → ℝ) := LinearMap.ker wForm
    have hHw_ne_top : Hw ≠ ⊤ := by
      intro htop
      let e₀ : T → ℝ := Pi.single ⟨j₀, hj₀T⟩ 1
      have hmem : e₀ ∈ Hw := htop ▸ Submodule.mem_top
      change (∑ j : T, w j.val * e₀ j) = 0 at hmem
      simp [e₀, Pi.single_apply, hj₀] at hmem
    have hHw_dim : Module.finrank ℝ Hw < T.card := by
      have hlt := Submodule.finrank_lt hHw_ne_top
      simpa [Module.finrank_pi, Fintype.card_coe] using hlt
    let uSeq : Fin m' → (T → ℝ) :=
      fun t ↦ resLinearMap T (hybridRowVec Z A C W_set ω (eqvI t).val)
    have hu_in_Hw : ∀ t : Fin m', uSeq t ∈ Hw := fun t ↦ by
      change (∑ j : T, w j.val * hybridRowVec Z A C W_set ω (eqvI t).val j.val) = 0
      rw [Finset.sum_coe_sort T (fun x ↦ w x * hybridRowVec Z A C W_set ω (eqvI t).val x)]
      have hfull := hw_orth (eqvI t).val (eqvI t).property
      rw [← hfull]
      refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ ?_
      have hw0 : w j = 0 := by simpa [T] using hj
      simp [hw0]
    let G : Finset (Fin m') := greedyPivotSteps uSeq
    have hspan_le_Hw : Submodule.span ℝ (Set.range uSeq) ≤ Hw :=
      Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact hu_in_Hw t)
    have hG_card : G.card < s₀ := by
      have hli_u := linearIndependent_greedyPivotSteps uSeq
      let uSub : ↥G → ↥Hw := fun g ↦ ⟨uSeq g.val, hu_in_Hw g.val⟩
      have hli_Hw : LinearIndependent ℝ uSub := by
        rw [Fintype.linearIndependent_iff] at hli_u ⊢
        intro c hc
        apply hli_u c
        have hval := congr_arg Subtype.val hc
        simpa [uSub] using hval
      have hle := hli_Hw.fintype_card_le_finrank
      simp only [Fintype.card_coe] at hle
      exact (hle.trans_lt hHw_dim).trans hw_card
    have hG_mem : G ∈ GFam :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hG_card⟩
    refine Set.mem_iUnion₂.mpr ⟨(T, G), Finset.mem_product.mpr ⟨hT_mem, hG_mem⟩, ?_⟩
    intro t ht_notG
    have hpref_le : prefSpan T t ω ≤ Hw := by
      refine (Submodule.span_mono ?_).trans hspan_le_Hw
      rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
    have hdim_lt : Module.finrank ℝ (prefSpan T t ω) < T.card :=
      (Submodule.finrank_mono hpref_le).trans_lt hHw_dim
    have hmem_pref : uSeq t ∈ prefSpan T t ω := by
      by_contra hnot
      exact ht_notG (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnot⟩)
    exact ⟨hdim_lt, hmem_pref⟩
  -- 2. For each `(T, G) ∈ TFam ×ˢ GFam`, `coupledProb α α₀ (pairEvent (T, G)) ≤ qMax ^ (m' - s₀)`
  have hpair_bound : ∀ p ∈ TFam ×ˢ GFam,
      coupledProb α α₀ (pairEvent p) ≤ qMax ^ (m' - s₀) := by
    rintro ⟨T, G⟩ hp
    obtain ⟨hT_mem, hG_mem⟩ := Finset.mem_product.mp hp
    have hG_lt : G.card < s₀ := (Finset.mem_filter.mp hG_mem).2
    let stepEvent : ℕ → Set (RowCube n × RowCube n) := fun k ↦
      {ω | ∀ t : Fin m', t.val < k → t ∉ G →
        Module.finrank ℝ (prefSpan T t ω) < T.card ∧
          hybridRowVec Z A C W_set ω (eqvI t).val ∈ (prefSpan T t ω).comap (resLinearMap T)}
    have hstep_ind : ∀ k : ℕ, (hk : k ≤ m') →
        coupledProb α α₀ (stepEvent k) ≤
          qMax ^ ((Finset.univ.filter fun t : Fin m' ↦ t.val < k ∧ t ∉ G).card) := by
      intro k hk
      induction k with
      | zero =>
        have h0 : (Finset.univ.filter fun t : Fin m' ↦ t.val < 0 ∧ t ∉ G) = ∅ := by ext t; simp
        rw [h0, Finset.card_empty, pow_zero]
        exact coupledProb_le_one hα0 hα1 hα₀0 hα₀1 _
      | succ k ih =>
        have hk_lt : k < m' := hk
        let t₀ : Fin m' := ⟨k, hk_lt⟩
        let i₀ : Fin n := (eqvI t₀).val
        have hpref_inv_snd : ∀ s : Fin m', s ≤ t₀ → ∀ ω κ,
            prefSpan T s (ω.1, Function.update ω.2 i₀ κ) = prefSpan T s ω := by
          intro s hs ω κ
          dsimp [prefSpan]
          congr 1; ext v; simp only [Set.mem_image]
          refine exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
          have hne_r : (eqvI r).val ≠ i₀ := fun h ↦ by
            have heq : r = t₀ := eqvI.injective (Subtype.ext h)
            have hr_lt : r < t₀ := lt_of_lt_of_le hr hs
            exact hr_lt.ne heq
          rw [hybridRowVec_update_snd_of_ne Z A C W_set ω hne_r κ]
        have hpref_inv_fst : ∀ s : Fin m', s ≤ t₀ → ∀ ω κ,
            prefSpan T s (Function.update ω.1 i₀ κ, ω.2) = prefSpan T s ω := by
          intro s hs ω κ
          dsimp [prefSpan]
          congr 1; ext v; simp only [Set.mem_image]
          refine exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
          have hne_r : (eqvI r).val ≠ i₀ := fun h ↦ by
            have heq : r = t₀ := eqvI.injective (Subtype.ext h)
            have hr_lt : r < t₀ := lt_of_lt_of_le hr hs
            exact hr_lt.ne heq
          simp [hybridRowVec, Function.update_of_ne hne_r]
        by_cases ht₀G : t₀ ∈ G
        · have heq_filt : (Finset.univ.filter fun t : Fin m' ↦ t.val < k + 1 ∧ t ∉ G) =
              Finset.univ.filter (fun t : Fin m' ↦ t.val < k ∧ t ∉ G) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun ⟨hlt1, hnotG⟩ ↦ ⟨?_, hnotG⟩, fun ⟨hltk, hnotG⟩ ↦ ⟨by omega, hnotG⟩⟩
            have hne_k : t.val ≠ k := fun hval ↦ hnotG (by convert ht₀G; exact Fin.ext hval)
            omega
          have hsub_ev : stepEvent (k + 1) ⊆ stepEvent k :=
            fun ω hω t ht_lt ↦ hω t (by omega)
          rw [heq_filt]
          exact (coupledProb_mono hα0 hα1 hα₀0 hα₀1 hsub_ev).trans (ih hk_lt.le)
        · have hcard_filt : (Finset.univ.filter fun t : Fin m' ↦ t.val < k + 1 ∧ t ∉ G).card =
              (Finset.univ.filter fun t : Fin m' ↦ t.val < k ∧ t ∉ G).card + 1 := by
            have hins : (Finset.univ.filter fun t : Fin m' ↦ t.val < k + 1 ∧ t ∉ G) =
                insert t₀ (Finset.univ.filter fun t : Fin m' ↦ t.val < k ∧ t ∉ G) := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hlt1, hnotG⟩
                by_cases htk : t.val = k
                · exact Or.inl (Fin.ext htk)
                · exact Or.inr ⟨by omega, hnotG⟩
              · rintro (rfl | ⟨hltk, hnotG⟩)
                · exact ⟨by simp [t₀], ht₀G⟩
                · exact ⟨by omega, hnotG⟩
            have hnot_mem : t₀ ∉ Finset.univ.filter (fun t : Fin m' ↦ t.val < k ∧ t ∉ G) := by
              simp [t₀]
            rw [hins, Finset.card_insert_of_notMem hnot_mem]
          let Ek : Set (RowCube n × RowCube n) :=
            {ω | ω ∈ stepEvent k ∧ Module.finrank ℝ (prefSpan T t₀ ω) < T.card}
          let Sk : RowCube n × RowCube n → Submodule ℝ (Fin n → ℝ) :=
            fun ω ↦ (prefSpan T t₀ ω).comap (resLinearMap T)
          have hcodim_Ek : ∀ ω ∈ Ek, 1 ≤ n - Module.finrank ℝ (Sk ω) :=
            fun ω hω ↦ codim_comap_restrict_ge_one T (prefSpan T t₀ ω) hω.2
          have hEk_sub : Ek ⊆ stepEvent k := fun _ h ↦ h.1
          have hEk_inv_snd : ∀ ω κ, (ω.1, Function.update ω.2 i₀ κ) ∈ Ek ↔ ω ∈ Ek := by
            intro ω κ
            have hstep_iff : (ω.1, Function.update ω.2 i₀ κ) ∈ stepEvent k ↔ ω ∈ stepEvent k := by
              refine forall_congr' fun t ↦ imp_congr_right fun ht_lt ↦ imp_congr_right fun _ ↦ ?_
              have hle_t₀ : t ≤ t₀ := Fin.le_def.mpr ht_lt.le
              have hne_t : (eqvI t).val ≠ i₀ := fun h ↦ by
                have heq : t = t₀ := eqvI.injective (Subtype.ext h)
                exact ht_lt.ne (congr_arg Fin.val heq)
              rw [hpref_inv_snd t hle_t₀ ω κ, hybridRowVec_update_snd_of_ne Z A C W_set ω hne_t κ]
            exact and_congr hstep_iff (by rw [hpref_inv_snd t₀ le_rfl ω κ])
          have hEk_inv_fst : ∀ ω κ, (Function.update ω.1 i₀ κ, ω.2) ∈ Ek ↔ ω ∈ Ek := by
            intro ω κ
            have hstep_iff : (Function.update ω.1 i₀ κ, ω.2) ∈ stepEvent k ↔ ω ∈ stepEvent k := by
              refine forall_congr' fun t ↦ imp_congr_right fun ht_lt ↦ imp_congr_right fun _ ↦ ?_
              have hle_t₀ : t ≤ t₀ := Fin.le_def.mpr ht_lt.le
              have hne_t : (eqvI t).val ≠ i₀ := fun h ↦ by
                have heq : t = t₀ := eqvI.injective (Subtype.ext h)
                exact ht_lt.ne (congr_arg Fin.val heq)
              have hrow_eq : hybridRowVec Z A C W_set (Function.update ω.1 i₀ κ, ω.2) (eqvI t).val =
                  hybridRowVec Z A C W_set ω (eqvI t).val := by
                simp [hybridRowVec, Function.update_of_ne hne_t]
              rw [hpref_inv_fst t hle_t₀ ω κ, hrow_eq]
            exact and_congr hstep_iff (by rw [hpref_inv_fst t₀ le_rfl ω κ])
          have hstep_sub : stepEvent (k + 1) ⊆
              {ω | ω ∈ Ek ∧ hybridRowVec Z A C W_set ω i₀ ∈ Sk ω} := by
            intro ω hω
            have h_k : ω ∈ stepEvent k := fun t ht_lt ↦ hω t (by omega)
            have h_t₀ := hω t₀ (by simp [t₀]) ht₀G
            exact ⟨⟨h_k, h_t₀.1⟩, h_t₀.2⟩
          have hnext_le : coupledProb α α₀
              {ω | ω ∈ Ek ∧ hybridRowVec Z A C W_set ω i₀ ∈ Sk ω} ≤
              qMax ^ 1 * coupledProb α α₀ Ek := by
            by_cases hi₀W : i₀ ∈ W_set
            · have hset_eq : {ω | ω ∈ Ek ∧ hybridRowVec Z A C W_set ω i₀ ∈ Sk ω} =
                  {ω | ω ∈ Ek ∧
                    (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (ω.1 i₀ j)) ∈
                      Sk ω} := by
                ext ω; simp [hybridRowVec, hi₀W]
              rw [hset_eq]
              exact coupledProb_mem_subspace_fst_le hα0 hα1 hα₀0 hα₀1 hqW hAC
                hEk_inv_fst Sk (fun ω κ ↦ by dsimp [Sk]; rw [hpref_inv_fst t₀ le_rfl ω κ])
                hcodim_Ek
            · have hset_eq : {ω | ω ∈ Ek ∧ hybridRowVec Z A C W_set ω i₀ ∈ Sk ω} =
                  {ω | ω ∈ Ek ∧
                    (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (ω.2 i₀ j)) ∈ Sk ω} := by
                ext ω; simp [hybridRowVec, hi₀W]
              rw [hset_eq]
              exact coupledProb_mem_subspace_snd_le hα0 hα1 hα₀0 hα₀1 hqX hAC
                hEk_inv_snd Sk (fun ω κ ↦ by dsimp [Sk]; rw [hpref_inv_snd t₀ le_rfl ω κ])
                hcodim_Ek
          rw [hcard_filt, pow_succ']
          calc
            coupledProb α α₀ (stepEvent (k + 1))
              ≤ coupledProb α α₀ {ω | ω ∈ Ek ∧ hybridRowVec Z A C W_set ω i₀ ∈ Sk ω} :=
                coupledProb_mono hα0 hα1 hα₀0 hα₀1 hstep_sub
            _ ≤ qMax ^ 1 * coupledProb α α₀ Ek := hnext_le
            _ ≤ qMax * coupledProb α α₀ (stepEvent k) := by
                rw [pow_one]
                exact mul_le_mul_of_nonneg_left
                  (coupledProb_mono hα0 hα1 hα₀0 hα₀1 hEk_sub) hq0
            _ ≤ qMax * qMax ^ (Finset.univ.filter fun t : Fin m' ↦ t.val < k ∧ t ∉ G).card :=
                mul_le_mul_of_nonneg_left (ih hk_lt.le) hq0
    have hfinal_eq : pairEvent (T, G) = stepEvent m' := by
      ext ω
      exact forall_congr' fun t ↦ ⟨fun h _ ↦ h, fun h ↦ h t.isLt⟩
    have hfilt_compl : (Finset.univ.filter fun t : Fin m' ↦ t.val < m' ∧ t ∉ G) = Gᶜ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨t.isLt, h⟩⟩
    rw [hfinal_eq]
    calc
      coupledProb α α₀ (stepEvent m')
        ≤ qMax ^ (Finset.univ.filter fun t : Fin m' ↦ t.val < m' ∧ t ∉ G).card :=
          hstep_ind m' le_rfl
      _ = qMax ^ (m' - G.card) := by
          rw [hfilt_compl, Finset.card_compl, Fintype.card_fin]
      _ ≤ qMax ^ (m' - s₀) := pow_le_pow_of_le_one hq0 hq1 (by omega)
  -- 3. Sum over `TFam ×ˢ GFam`
  have hm'_pos : 1 ≤ m' := le_trans hs₀ hm'
  have hm'_le_n : m' ≤ n := by
    dsimp [m']
    calc
      I'.card ≤ Fintype.card (Fin n) := Finset.card_le_univ I'
      _ = n := Fintype.card_fin n
  have hT_card_le : TFam.card ≤ s₀ * n ^ s₀ := by
    simpa [TFam, Fintype.card_fin] using card_powerset_lt_le (α := Fin n) (s₀ := s₀)
      (by simpa using hn1)
  have hG_card_le : GFam.card ≤ s₀ * n ^ s₀ := by
    calc
      GFam.card ≤ s₀ * m' ^ s₀ := by
        simpa [GFam, Fintype.card_fin] using card_powerset_lt_le (α := Fin m') (s₀ := s₀)
          (by simpa using hm'_pos)
      _ ≤ s₀ * n ^ s₀ := Nat.mul_le_mul_left s₀ (Nat.pow_le_pow_left hm'_le_n s₀)
  calc
    coupledProb α α₀
        {ω | ∃ w : Fin n → ℝ, w ≠ 0 ∧
          (Finset.univ.filter fun j : Fin n ↦ w j ≠ 0).card < s₀ ∧
          ∀ i ∈ I', ∑ j : Fin n, w j * hybridRowVec Z A C W_set ω i j = 0}
      ≤ coupledProb α α₀ (⋃ p ∈ TFam ×ˢ GFam, pairEvent p) :=
        coupledProb_mono hα0 hα1 hα₀0 hα₀1 hsub_union
    _ ≤ ∑ p ∈ TFam ×ˢ GFam, coupledProb α α₀ (pairEvent p) :=
        coupledProb_finset_biUnion_le hα0 hα1 hα₀0 hα₀1 (TFam ×ˢ GFam) pairEvent
    _ ≤ ∑ _p ∈ TFam ×ˢ GFam, qMax ^ (m' - s₀) := Finset.sum_le_sum hpair_bound
    _ = ((TFam.card * GFam.card : ℕ) : ℝ) * qMax ^ (m' - s₀) := by
        simp [Finset.card_product]
    _ ≤ (((s₀ * n ^ s₀) * (s₀ * n ^ s₀) : ℕ) : ℝ) * qMax ^ (m' - s₀) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.mul_le_mul hT_card_le hG_card_le
    _ = (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀) * qMax ^ (m' - s₀) := by
        push_cast; rw [pow_mul]; ring

end OdlyzkoAndStopping

end ProbabilityTheory
