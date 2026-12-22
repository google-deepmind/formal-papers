module

public import PaperLib.Combinatorics.DoubleSchubert.FinitaryPerm
public import TauCeti.Combinatorics.Young.Diagram

/-!
# Dominant Permutations, Dominant Approximations, Grassmannian Permutations, and Elementary Cycles

This module develops the theory of dominant permutations in `SymmInf := Equiv.Perm.finitary ℕ`,
their code Young diagrams and downward-induction covers from longest elements $w_0(n)$, the
recursive dominant approximation $\mu_v$ and reduced recursion word $W_v$ with its parabolic
word-support containment property, the dominant partition $\lambda(v) = Y(\mu_v)^{\mathrm{t}}$,
Grassmannian permutations $w_{\mu; m}$, and elementary cycles $c_{p, k} = w_{(1^p); k}$.

## Main declarations

- `Combinatorics.DoubleSchubert.IsDominant`, `codeDiagram`, `dominantDiagram`,
  `isDominant_longestPerm`, `exists_dominant_step_of_ne_longestPerm`:
  dominant permutations, code Young diagrams $Y(\mu)$, and single-cell dominant covers toward
  $w_0(n)$.
- `Combinatorics.DoubleSchubert.ascentCodeIndices`, `domApprox`, `domApproxWord`,
  `isDominant_domApprox`, `mul_wordProd_domApproxWord`, `wordProd_domApproxWord`,
  `length_domApproxWord`, `rightWeakLE_domApprox`, `domPartition`, `rowLen_domPartition`,
  `card_domPartition`:
  dominant approximation $\mu_v$, reduced word $W_v$, right weak order bound $v \le_R \mu_v$, and
  dominant partition $\lambda(v)$.
- `Combinatorics.DoubleSchubert.forall_gt_ascent_iff_forall_gt_lehmerCode_eq_zero`,
  `mem_domApproxWord_lt_of_forall_gt_ascent`, `mem_of_wordProd_eq_inv_mul_domApprox`:
  tail-ascent vanishing criterion and universal support containment of $W_v$ in any word for
  $v^{-1} \mu_v$.
- `Combinatorics.DoubleSchubert.IsGrassmannian`, `grassmannianPerm`,
  `lehmerCode_grassmannianPerm`, `isGrassmannian_grassmannianPerm`,
  `grassmannianPerm_strictMono_ge`, `grassmannianPerm_apply_of_lt`,
  `coxeterLength_grassmannianPerm`, `elemCyclePerm`, `lehmerCode_elemCyclePerm`,
  `coxeterLength_elemCyclePerm`, `isGrassmannian_elemCyclePerm`,
  `coxeterLength_elemCyclePerm_mul_simpleReflection_lt_iff`, `colOneDiagram`,
  `rowLen_colOneDiagram`, `elemCyclePerm_eq_grassmannianPerm`:
  Grassmannian permutations and elementary cycles.

## References

* Matthew J. Samuel, *A Molev-Sagan type formula for double Schubert polynomials*,
  arXiv:2401.11060 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.DoubleSchubert

section DominantDiagrams

/-- A permutation $\mu \in S_\infty$ is *dominant* if its Lehmer code $\mathfrak{c}(\mu)$ is
antitone. -/
def IsDominant (μ : SymmInf) : Prop := Antitone (lehmerCode μ)

@[simp, grind =] theorem isDominant_iff (μ : SymmInf) : IsDominant μ ↔ Antitone (lehmerCode μ) :=
  Iff.rfl

/-- Characterization of dominant permutations via adjacent Lehmer code inequalities. -/
theorem isDominant_iff_succ_le (μ : SymmInf) :
    IsDominant μ ↔ ∀ i : ℕ, lehmerCode μ (i + 1) ≤ lehmerCode μ i :=
  ⟨fun h i ↦ h (Nat.le_succ i), antitone_nat_of_succ_le⟩

/-- The identity permutation $1 \in S_\infty$ is dominant. -/
theorem isDominant_one : IsDominant 1 := fun _ _ _ ↦ by simp

/-- Every longest element $w_0(n)$ is dominant. -/
theorem isDominant_longestPerm (n : ℕ) : IsDominant (longestPerm n) := by
  rw [isDominant_iff_succ_le]; intro i; by_cases hi : i + 1 ≤ n
  · rw [lehmerCode_longestPerm_of_le hi, lehmerCode_longestPerm_of_le (by omega)]; omega
  · rw [lehmerCode_longestPerm_of_gt (by omega)]; exact Nat.zero_le _

/-- Nontrivial positive witness for `IsDominant`: $s_0 = w_0(1)$ is dominant. -/
theorem isDominant_simpleReflection_zero : IsDominant (simpleReflection 0) :=
  longestPerm_one ▸ isDominant_longestPerm 1

/-- Every simple reflection $s_{i+1}$ with $i + 1 \ge 1$ fails to be dominant. -/
theorem not_isDominant_simpleReflection_succ (i : ℕ) :
    ¬ IsDominant (simpleReflection (i + 1)) := fun hdom ↦ by
  have hle := (isDominant_iff_succ_le _).mp hdom i
  have h1 : lehmerCode (simpleReflection (i + 1)) (i + 1) = lehmerCode 1 (i + 2) + 1 := by
    simpa using lehmerCode_mul_simpleReflection_of_lt (w := 1) (i := i + 1) (by simp) (i + 1)
  have h0 : lehmerCode (simpleReflection (i + 1)) i = lehmerCode 1 i := by
    simpa [show i ≠ i + 1 by omega, show i ≠ i + 2 by omega] using
      lehmerCode_mul_simpleReflection_of_lt (w := 1) (i := i + 1) (by simp) i
  simp only [lehmerCode_one, FunLike.coe_zero, Pi.zero_apply] at h0 h1; omega

/-- Nontrivial negative witness for `IsDominant`: $s_1$ is not dominant. -/
theorem not_isDominant_simpleReflection_one : ¬ IsDominant (simpleReflection 1) :=
  not_isDominant_simpleReflection_succ 0

/-- The code diagram $\{(i, j) \in \mathbb{N}_0^2 \mid j < \mathfrak{c}(w)_i\}$ as a `Finset`. -/
noncomputable def codeDiagram (w : SymmInf) : Finset (ℕ × ℕ) :=
  (lehmerCode w).support.biUnion fun i ↦ (Finset.range (lehmerCode w i)).image (i, ·)

theorem codeDiagram_def (w : SymmInf) :
    codeDiagram w =
      (lehmerCode w).support.biUnion fun i ↦ (Finset.range (lehmerCode w i)).image (i, ·) := rfl

@[simp, grind =] theorem mem_codeDiagram_iff {w : SymmInf} {p : ℕ × ℕ} :
    p ∈ codeDiagram w ↔ p.2 < lehmerCode w p.1 := by
  simp only [codeDiagram, Finset.mem_biUnion, Finsupp.mem_support_iff, Finset.mem_image,
    Finset.mem_range]
  exact ⟨fun ⟨_, _, _, hlt, heq⟩ ↦ heq ▸ hlt, fun hlt ↦ ⟨p.1, by omega, p.2, hlt, rfl⟩⟩

/-- The cardinality of the code diagram of $w$ equals its Coxeter length $\ell(w)$. -/
theorem card_codeDiagram (w : SymmInf) : (codeDiagram w).card = coxeterLength w := by
  rw [codeDiagram, Finset.card_biUnion, ← sum_lehmerCode_eq_coxeterLength w, Finsupp.sum]
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Finset.card_range]
  · intro _ _ _ _ hij; exact Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hij (congrArg Prod.fst (h1'.trans h2'.symm))

/-- For a dominant permutation $\mu$, its code diagram packaged as a `YoungDiagram`. -/
noncomputable def dominantDiagram (μ : SymmInf) (hμ : IsDominant μ) : YoungDiagram where
  cells := codeDiagram μ
  isLowerSet := fun _ _ ⟨hi, hj⟩ hcell ↦ by
    rw [Finset.mem_coe, mem_codeDiagram_iff] at hcell ⊢
    exact lt_of_lt_of_le (lt_of_le_of_lt hj hcell) (hμ hi)

@[simp, grind =] theorem mem_dominantDiagram_iff {μ : SymmInf} (hμ : IsDominant μ) {p : ℕ × ℕ} :
    p ∈ dominantDiagram μ hμ ↔ p.2 < lehmerCode μ p.1 := mem_codeDiagram_iff

@[simp, grind =] theorem rowLen_dominantDiagram {μ : SymmInf} (hμ : IsDominant μ) (i : ℕ) :
    (dominantDiagram μ hμ).rowLen i = lehmerCode μ i := by
  rw [YoungDiagram.rowLen, Nat.find_eq_iff]; exact ⟨by simp, fun j hj ↦ by simp [hj]⟩

@[simp] theorem card_dominantDiagram {μ : SymmInf} (hμ : IsDominant μ) :
    (dominantDiagram μ hμ).card = coxeterLength μ := card_codeDiagram μ

/-- Downward-induction step for dominant permutations in $S_{n+1}$: if $\mu \neq w_0(n)$ is
dominant in $S_{n+1}$, there exists $r < n$ with equal adjacent code rows
$\mathfrak{c}(\mu)_r = \mathfrak{c}(\mu)_{r+1}$ such that $\mu s_r \in S_{n+1}$ is dominant,
$\ell(\mu s_r) = \ell(\mu) + 1$, and $Y(\mu s_r) = Y(\mu) \cup \{(r, \mathfrak{c}(\mu)_r)\}$. -/
theorem exists_dominant_step_of_ne_longestPerm {n : ℕ} {μ : SymmInf}
    (hμS : μ ∈ symmSubgroup (n + 1)) (hdom : IsDominant μ) (hne : μ ≠ longestPerm n) :
    ∃ r < n, lehmerCode μ r = lehmerCode μ (r + 1) ∧
      μ * simpleReflection r ∈ symmSubgroup (n + 1) ∧
      IsDominant (μ * simpleReflection r) ∧
      coxeterLength (μ * simpleReflection r) = coxeterLength μ + 1 ∧
      (r, lehmerCode μ r) ∉ codeDiagram μ ∧
      codeDiagram (μ * simpleReflection r) = insert (r, lehmerCode μ r) (codeDiagram μ) := by
  classical
  let B := (Finset.range n).filter fun j ↦ lehmerCode μ j < n - j
  have hbad : B.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]; intro hemp; apply hne; apply lehmerCode_injective; ext j
    by_cases hj : j < n
    · have hnot : j ∉ B := by simp [hemp]
      have hlt_bd := lehmerCode_lt_of_mem_symmSubgroup hμS (show j < n + 1 by omega)
      rw [lehmerCode_longestPerm_of_le (by omega)]
      simp only [B, Finset.mem_filter, Finset.mem_range, hj, true_and] at hnot
      omega
    · rcases eq_or_ne j n with rfl | _
      · have := lehmerCode_lt_of_mem_symmSubgroup hμS (Nat.lt_succ_self j)
        rw [lehmerCode_longestPerm_of_le le_rfl]; omega
      · rw [lehmerCode_eq_zero_of_mem_symmSubgroup hμS (by omega),
          lehmerCode_longestPerm_of_gt (by omega)]
  set i := B.max' hbad
  have hi_mem := Finset.mem_filter.mp (Finset.max'_mem B hbad)
  have hi_lt : i < n := Finset.mem_range.mp hi_mem.1
  have hi_code : lehmerCode μ i < n - i := hi_mem.2
  have hi1_eq : lehmerCode μ (i + 1) = n - 1 - i := by
    rcases eq_or_lt_of_le (Nat.add_one_le_of_lt hi_lt) with heq | hlt
    · have := lehmerCode_lt_of_mem_symmSubgroup hμS (Nat.lt_succ_self n); rw [heq]; omega
    · by_contra hne1
      have hlt_bd := lehmerCode_lt_of_mem_symmSubgroup hμS (show i + 1 < n + 1 by omega)
      have hmax : i + 1 ≤ i :=
        Finset.le_max' B (i + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by omega⟩)
      omega
  have hci_eq : lehmerCode μ i = n - 1 - i := by
    have : lehmerCode μ (i + 1) ≤ lehmerCode μ i := hdom (Nat.le_succ i); omega
  set c := lehmerCode μ i
  let C := (Finset.range (i + 1)).filter fun j ↦ lehmerCode μ j = c
  have hS : C.Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self i), rfl⟩⟩
  set r := C.min' hS
  have hr_mem := Finset.mem_filter.mp (Finset.min'_mem C hS)
  have hr_le : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem.1)
  have hrc : lehmerCode μ r = c := hr_mem.2
  have hr1c : lehmerCode μ (r + 1) = c := le_antisymm (hrc ▸ hdom (Nat.le_succ r))
    (by rw [show c = lehmerCode μ (i + 1) by omega]; exact hdom (by omega))
  have hlen : coxeterLength (μ * simpleReflection r) = coxeterLength μ + 1 :=
    (coxeterLength_mul_simpleReflection_eq_add_one_iff_lehmerCode_le μ r).mpr (by omega)
  have hlt_perm : (μ : Equiv.Perm ℕ) r < (μ : Equiv.Perm ℕ) (r + 1) :=
    coxeterLength_lt_mul_simpleReflection_iff.mp (by omega)
  refine ⟨r, lt_of_le_of_lt hr_le hi_lt, hrc.trans hr1c.symm,
    mul_mem hμS ((simpleReflection_mem_symmSubgroup_iff r (n + 1)).mpr (by omega)),
    (isDominant_iff_succ_le _).mpr fun k ↦ ?_, hlen,
    fun hmem ↦ (lt_irrefl _) (mem_codeDiagram_iff.mp hmem), ?_⟩
  · rw [lehmerCode_mul_simpleReflection_of_lt hlt_perm (k + 1),
      lehmerCode_mul_simpleReflection_of_lt hlt_perm k]
    by_cases hk1 : k + 1 = r
    · have hk_lt : c < lehmerCode μ k := lt_of_le_of_ne (by rw [← hrc]; exact hdom (by omega))
        fun heq ↦ by
          have hmin : r ≤ k := Finset.min'_le C k
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq.symm⟩)
          omega
      split_ifs <;> omega
    · by_cases hkr : k = r
      · subst hkr; split_ifs <;> omega
      · by_cases hkr1 : k = r + 1
        · subst hkr1
          have : lehmerCode μ (r + 1 + 1) ≤ lehmerCode μ (r + 1) := hdom (Nat.le_succ _)
          split_ifs <;> omega
        · have : lehmerCode μ (k + 1) ≤ lehmerCode μ k := hdom (Nat.le_succ k)
          split_ifs <;> omega
  · ext ⟨a, b⟩
    simp only [mem_codeDiagram_iff, Finset.mem_insert, Prod.mk.injEq,
      lehmerCode_mul_simpleReflection_of_lt hlt_perm a]
    by_cases har : a = r
    · subst har; rw [ite_eq_left rfl, hr1c, hrc]; omega
    · rw [ite_eq_right har]; by_cases har1 : a = r + 1
      · subst har1; rw [ite_eq_left rfl, hrc, hr1c]
        exact ⟨Or.inr, fun h ↦ h.elim (fun h1 ↦ absurd h1.1 (by omega)) id⟩
      · rw [ite_eq_right har1]; exact ⟨Or.inr, fun h ↦ h.elim (fun h1 ↦ absurd h1.1 har) id⟩

end DominantDiagrams

section DominantApproximation

/-- The finite set of indices $i \in \mathbb{N}_0$ with $\mathfrak{c}(v)_i < \mathfrak{c}(v)_{i+1}$.
-/
noncomputable def ascentCodeIndices (v : SymmInf) : Finset ℕ :=
  (((lehmerCode v).support.filter (0 < ·)).image (· - 1)).filter
    fun i ↦ lehmerCode v i < lehmerCode v (i + 1)

@[simp, grind =] theorem mem_ascentCodeIndices_iff {v : SymmInf} {i : ℕ} :
    i ∈ ascentCodeIndices v ↔ lehmerCode v i < lehmerCode v (i + 1) := by
  simp only [ascentCodeIndices, Finset.mem_filter, Finset.mem_image, Finsupp.mem_support_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨i + 1, ⟨by omega, Nat.succ_pos i⟩, Nat.add_sub_cancel i 1⟩, h⟩⟩

@[simp] theorem ascentCodeIndices_eq_empty_iff {v : SymmInf} :
    ascentCodeIndices v = ∅ ↔ IsDominant v := by
  rw [Finset.eq_empty_iff_forall_notMem, isDominant_iff_succ_le]
  simp only [mem_ascentCodeIndices_iff, not_lt]

private noncomputable def domBound (w : SymmInf) : ℕ :=
  @Nat.find (fun n ↦ w ∈ symmSubgroup n) (Classical.decPred _) (exists_mem_symmSubgroup w)

private theorem mem_symmSubgroup_domBound (w : SymmInf) : w ∈ symmSubgroup (domBound w) :=
  @Nat.find_spec (fun n ↦ w ∈ symmSubgroup n) (Classical.decPred _) (exists_mem_symmSubgroup w)

private theorem domBound_le {w : SymmInf} {n : ℕ} (hw : w ∈ symmSubgroup n) : domBound w ≤ n :=
  @Nat.find_min' (fun m ↦ w ∈ symmSubgroup m) (Classical.decPred _)
    (exists_mem_symmSubgroup w) n hw

private noncomputable def domMeasure (v : SymmInf) : ℕ :=
  (domBound v).choose 2 - coxeterLength v

private theorem domMeasure_mul_simpleReflection_lt {v : SymmInf}
    (hne : (ascentCodeIndices v).Nonempty) :
    domMeasure (v * simpleReflection ((ascentCodeIndices v).max' hne)) < domMeasure v := by
  set i := (ascentCodeIndices v).max' hne
  have hi : lehmerCode v i < lehmerCode v (i + 1) :=
    mem_ascentCodeIndices_iff.mp (Finset.max'_mem _ hne)
  have hbd : i + 1 < domBound v := by_contra fun hle ↦ by
    have := lehmerCode_eq_zero_of_mem_symmSubgroup (mem_symmSubgroup_domBound v)
      (Nat.le_of_not_lt hle); omega
  have hmem : v * simpleReflection i ∈ symmSubgroup (domBound v) :=
    mul_mem (mem_symmSubgroup_domBound v)
      ((simpleReflection_mem_symmSubgroup_iff i (domBound v)).mpr hbd)
  have hchoose_le := Nat.choose_le_choose 2 (domBound_le hmem)
  have hlen := (coxeterLength_mul_simpleReflection_eq_add_one_iff_lehmerCode_le v i).mpr hi.le
  have hle_choose : coxeterLength (v * simpleReflection i) ≤
      (domBound (v * simpleReflection i)).choose 2 := by
    have hpb := mem_symmSubgroup_domBound (v * simpleReflection i)
    rcases hp : domBound (v * simpleReflection i) with _ | m
    · rw [hp] at hpb
      rw [show v * simpleReflection i = 1 by ext k; exact hpb k (Nat.zero_le k), coxeterLength_one]
      rfl
    · rw [hp] at hpb; have := coxeterLength_inv_mul_longestPerm_add hpb; omega
  dsimp only [domMeasure]; omega

private noncomputable def domApproxPair (v : SymmInf) : SymmInf × List ℕ :=
  if hne : (ascentCodeIndices v).Nonempty then
    let i := (ascentCodeIndices v).max' hne
    let res := domApproxPair (v * simpleReflection i)
    (res.1, i :: res.2)
  else (v, [])
termination_by domMeasure v
decreasing_by exact domMeasure_mul_simpleReflection_lt hne

/-- The dominant approximation $\mu_v \in S_\infty$ of $v \in S_\infty$. -/
@[no_expose] noncomputable def domApprox (v : SymmInf) : SymmInf := (domApproxPair v).1

/-- The canonical recursion word $W_v$ transforming $v$ into its dominant approximation $\mu_v$. -/
@[no_expose] noncomputable def domApproxWord (v : SymmInf) : List ℕ := (domApproxPair v).2

theorem domApprox_of_isDominant {v : SymmInf} (hv : IsDominant v) : domApprox v = v := by
  rw [domApprox, domApproxPair.eq_def, dite_eq_right
    (by rwa [← Finset.ne_empty_iff_nonempty, not_not, ascentCodeIndices_eq_empty_iff])]

/-- When $v$ is dominant, the canonical recursion word $W_v$ is empty. -/
theorem domApproxWord_of_isDominant {v : SymmInf} (hv : IsDominant v) : domApproxWord v = [] := by
  rw [domApproxWord, domApproxPair.eq_def, dite_eq_right
    (by rwa [← Finset.ne_empty_iff_nonempty, not_not, ascentCodeIndices_eq_empty_iff])]

/-- One-step recursion for `domApprox` when $v$ is not dominant. -/
theorem domApprox_of_not_isDominant {v : SymmInf} (hv : ¬ IsDominant v) :
    domApprox v = domApprox
      (v * simpleReflection ((ascentCodeIndices v).max'
        (Finset.ne_empty_iff_nonempty.mp (mt ascentCodeIndices_eq_empty_iff.mp hv)))) := by
  conv_lhs => rw [domApprox, domApproxPair.eq_def,
    dite_eq_left (Finset.ne_empty_iff_nonempty.mp (mt ascentCodeIndices_eq_empty_iff.mp hv))]
  rfl

/-- One-step recursion for `domApproxWord` when $v$ is not dominant. -/
theorem domApproxWord_of_not_isDominant {v : SymmInf} (hv : ¬ IsDominant v) :
    domApproxWord v =
      (ascentCodeIndices v).max'
        (Finset.ne_empty_iff_nonempty.mp (mt ascentCodeIndices_eq_empty_iff.mp hv)) ::
      domApproxWord (v * simpleReflection ((ascentCodeIndices v).max'
        (Finset.ne_empty_iff_nonempty.mp (mt ascentCodeIndices_eq_empty_iff.mp hv)))) := by
  conv_lhs => rw [domApproxWord, domApproxPair.eq_def,
    dite_eq_left (Finset.ne_empty_iff_nonempty.mp (mt ascentCodeIndices_eq_empty_iff.mp hv))]
  rfl

private theorem domApprox_ind (P : SymmInf → Prop) (hbase : ∀ v, IsDominant v → P v)
    (hstep : ∀ v (hv : ¬ IsDominant v),
      P (v * simpleReflection ((ascentCodeIndices v).max'
        (Finset.ne_empty_iff_nonempty.mp (mt ascentCodeIndices_eq_empty_iff.mp hv)))) → P v)
    (v : SymmInf) : P v := by
  obtain ⟨m, hm⟩ : ∃ m, domMeasure v = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    by_cases hv : IsDominant v
    exacts [hbase v hv, hstep v hv (ih _ (hm ▸ domMeasure_mul_simpleReflection_lt _) _ rfl)]

/-- For every $v \in S_\infty$, its dominant approximation $\mu_v$ is dominant. -/
theorem isDominant_domApprox (v : SymmInf) : IsDominant (domApprox v) :=
  domApprox_ind (fun u ↦ IsDominant (domApprox u))
    (fun _ hv ↦ by rwa [domApprox_of_isDominant hv])
    (fun _ hv ih ↦ by rwa [domApprox_of_not_isDominant hv]) v

/-- Right-multiplying $v$ by the word product of $W_v$ yields $\mu_v$. -/
theorem mul_wordProd_domApproxWord (v : SymmInf) :
    v * wordProd (domApproxWord v) = domApprox v :=
  domApprox_ind (fun u ↦ u * wordProd (domApproxWord u) = domApprox u)
    (fun _ hv ↦ by rw [domApprox_of_isDominant hv, domApproxWord_of_isDominant hv]; simp)
    (fun _ hv ih ↦ by
      rw [domApproxWord_of_not_isDominant hv, domApprox_of_not_isDominant hv, wordProd_cons,
        ← mul_assoc]; exact ih) v

/-- The word product of $W_v$ equals $v^{-1} \mu_v$. -/
theorem wordProd_domApproxWord (v : SymmInf) :
    wordProd (domApproxWord v) = v⁻¹ * domApprox v := by
  rw [← mul_wordProd_domApproxWord v, inv_mul_cancel_left]

/-- Coxeter length of $\mu_v$ equals $\ell(v) + |W_v|$. -/
theorem coxeterLength_domApprox (v : SymmInf) :
    coxeterLength (domApprox v) = coxeterLength v + (domApproxWord v).length :=
  domApprox_ind (fun u ↦ coxeterLength (domApprox u) = coxeterLength u + (domApproxWord u).length)
    (fun _ hv ↦ by rw [domApprox_of_isDominant hv, domApproxWord_of_isDominant hv]; simp)
    (fun u hv ih ↦ by
      have hne := Finset.ne_empty_iff_nonempty.mp (mt ascentCodeIndices_eq_empty_iff.mp hv)
      have hlt := mem_ascentCodeIndices_iff.mp (Finset.max'_mem _ hne)
      have hlen := (coxeterLength_mul_simpleReflection_eq_add_one_iff_lehmerCode_le u _).mpr hlt.le
      rw [domApprox_of_not_isDominant hv, domApproxWord_of_not_isDominant hv, List.length_cons]
      omega) v

/-- The recursion word $W_v$ has length equal to $\ell(v^{-1} \mu_v)$ (it is reduced). -/
theorem length_domApproxWord (v : SymmInf) :
    (domApproxWord v).length = coxeterLength (v⁻¹ * domApprox v) := by
  have h1 := coxeterLength_domApprox v
  have h2 := coxeterLength_mul_le v (v⁻¹ * domApprox v)
  have h3 : coxeterLength (v⁻¹ * domApprox v) ≤ (domApproxWord v).length := by
    rw [← wordProd_domApproxWord]; exact coxeterLength_wordProd_le _
  simp only [mul_inv_cancel_left] at h2; omega

/-- Every permutation $v \in S_\infty$ lies below $\mu_v$ in right weak order. -/
theorem rightWeakLE_domApprox (v : SymmInf) : RightWeakLE v (domApprox v) := by
  rw [rightWeakLE_def, ← length_domApproxWord, coxeterLength_domApprox]

/-- The dominant partition $\lambda(v) = Y(\mu_v)^{\mathrm{t}}$ associated to $v \in S_\infty$. -/
noncomputable def domPartition (v : SymmInf) : YoungDiagram :=
  (dominantDiagram (domApprox v) (isDominant_domApprox v)).transpose

theorem domPartition_def (v : SymmInf) :
    domPartition v = (dominantDiagram (domApprox v) (isDominant_domApprox v)).transpose := rfl

/-- The $q$-th row length of $\lambda(v)$ counts indices $i$ with $\mathfrak{c}(\mu_v)_i > q$. -/
theorem rowLen_domPartition (v : SymmInf) (q : ℕ) :
    (domPartition v).rowLen q =
      ((lehmerCode (domApprox v)).support.filter fun i ↦ q < lehmerCode (domApprox v) i).card := by
  rw [domPartition, YoungDiagram.rowLen_transpose, YoungDiagram.colLen_eq_card, YoungDiagram.col]
  refine Finset.card_bij (fun p _ ↦ p.1)
    (fun ⟨i, j⟩ hp ↦ ?_) (fun _ h₁ _ h₂ h ↦ ?_) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, YoungDiagram.mem_cells, mem_dominantDiagram_iff] at hp
    rcases hp with ⟨hq, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j) hq)), hq⟩
  · exact Prod.ext h ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
  · simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hi
    exact ⟨(i, q), Finset.mem_filter.mpr
      ⟨(mem_dominantDiagram_iff (isDominant_domApprox v)).mpr hi.2, rfl⟩, rfl⟩

/-- The zero-th column length of $\lambda(v)$ equals $\mathfrak{c}(\mu_v)_0$. -/
theorem colLen_zero_domPartition (v : SymmInf) :
    (domPartition v).colLen 0 = lehmerCode (domApprox v) 0 := by
  rw [domPartition, YoungDiagram.colLen_transpose, rowLen_dominantDiagram]

/-- The number of cells of $\lambda(v)$ equals $\ell(\mu_v)$. -/
theorem card_domPartition (v : SymmInf) :
    (domPartition v).card = coxeterLength (domApprox v) := by
  rw [domPartition, YoungDiagram.card_transpose, card_dominantDiagram]

private theorem ascent_iff_lehmerCode_zero_aux (v : SymmInf) (P : ℕ → Prop)
    (hmono : ∀ {a b}, P a → a ≤ b → P b) :
    (∀ i, P i → coxeterLength v < coxeterLength (v * simpleReflection i)) ↔
      ∀ i, P i → lehmerCode v i = 0 := by
  simp only [coxeterLength_lt_mul_simpleReflection_iff, lehmerCode_eq_zero_iff_forall_lt]
  refine ⟨fun h i hi j hij ↦ ?_, fun h i hi ↦ h i hi (i + 1) (Nat.lt_succ_self i)⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
  induction k with
  | zero => exact h i hi
  | succ m ih => exact (ih (by omega)).trans (h (i + (m + 1)) (hmono hi (by omega)))

/-- For $v \in S_\infty$ and $p \in \mathbb{N}_0$, $\ell(v s_i) > \ell(v)$ for all $i > p$ iff
$\mathfrak{c}(v)_i = 0$ for all $i > p$. -/
theorem forall_gt_ascent_iff_forall_gt_lehmerCode_eq_zero (v : SymmInf) (p : ℕ) :
    (∀ i > p, coxeterLength v < coxeterLength (v * simpleReflection i)) ↔
      ∀ i > p, lehmerCode v i = 0 :=
  ascent_iff_lehmerCode_zero_aux v (p < ·) fun h hab ↦ lt_of_lt_of_le h hab

/-- For $v \in S_\infty$ and $p \in \mathbb{N}_0$, $\ell(v s_i) > \ell(v)$ for all $i \ge p$ iff
$\mathfrak{c}(v)_i = 0$ for all $i \ge p$. -/
theorem forall_ge_ascent_iff_forall_ge_lehmerCode_eq_zero (v : SymmInf) (p : ℕ) :
    (∀ i ≥ p, coxeterLength v < coxeterLength (v * simpleReflection i)) ↔
      ∀ i ≥ p, lehmerCode v i = 0 :=
  ascent_iff_lehmerCode_zero_aux v (p ≤ ·) fun h hab ↦ le_trans h hab

private theorem mem_domApproxWord_lt_of_lehmerCode_zero {p : ℕ} :
    ∀ v : SymmInf, (∀ i > p, lehmerCode v i = 0) → ∀ j ∈ domApproxWord v, j < p :=
  domApprox_ind (fun u ↦ (∀ i > p, lehmerCode u i = 0) → ∀ j ∈ domApproxWord u, j < p)
    (fun u hdom _ j hj ↦ by rw [domApproxWord_of_isDominant hdom] at hj; simp at hj)
    (fun u hndom ih hc j hj ↦ by
      have hne := Finset.ne_empty_iff_nonempty.mp (mt ascentCodeIndices_eq_empty_iff.mp hndom)
      set k := (ascentCodeIndices u).max' hne
      have hk_lt : lehmerCode u k < lehmerCode u (k + 1) :=
        mem_ascentCodeIndices_iff.mp (Finset.max'_mem _ hne)
      have hkp : k < p := by_contra fun _ ↦ by have := hc (k + 1) (by omega); omega
      have huk : (u : Equiv.Perm ℕ) k < (u : Equiv.Perm ℕ) (k + 1) :=
        coxeterLength_lt_mul_simpleReflection_iff.mp <| by
          rw [(coxeterLength_mul_simpleReflection_eq_add_one_iff_lehmerCode_le u k).mpr hk_lt.le]
          omega
      have hc' : ∀ i > p, lehmerCode (u * simpleReflection k) i = 0 := fun i hi ↦ by
        rw [lehmerCode_mul_simpleReflection_of_lt huk, ite_eq_right (by omega),
          ite_eq_right (by omega)]; exact hc i hi
      rw [domApproxWord_of_not_isDominant hndom] at hj
      exact (List.mem_cons.mp hj).elim (fun h ↦ h ▸ hkp) (ih hc' j))

/-- If $\ell(v s_i) > \ell(v)$ for all $i > p$, then every letter $j$ in $W_v$ satisfies $j < p$.
-/
theorem mem_domApproxWord_lt_of_forall_gt_ascent {v : SymmInf} {p : ℕ}
    (hv : ∀ i > p, coxeterLength v < coxeterLength (v * simpleReflection i))
    {j : ℕ} (hj : j ∈ domApproxWord v) : j < p :=
  mem_domApproxWord_lt_of_lehmerCode_zero v
    ((forall_gt_ascent_iff_forall_gt_lehmerCode_eq_zero v p).mp hv) j hj

/-- Every letter appearing in $W_v$ appears in *any* word $L$ spelling $v^{-1} \mu_v$. -/
theorem mem_of_wordProd_eq_inv_mul_domApprox {v : SymmInf} {L : List ℕ}
    (hL : wordProd L = v⁻¹ * domApprox v) {r : ℕ} (hr : r ∈ domApproxWord v) : r ∈ L :=
  mem_of_wordProd_eq_of_reduced
    (by rw [wordProd_domApproxWord, length_domApproxWord])
    (hL.trans (wordProd_domApproxWord v).symm) hr

end DominantApproximation

section GrassmannianAndCycles

/-- A permutation $u \in S_\infty$ is *Grassmannian* if it has at most one right descent. -/
def IsGrassmannian (u : SymmInf) : Prop :=
  ∀ ⦃i j : ℕ⦄, coxeterLength (u * simpleReflection i) < coxeterLength u →
    coxeterLength (u * simpleReflection j) < coxeterLength u → i = j

@[simp, grind =] theorem isGrassmannian_iff (u : SymmInf) :
    IsGrassmannian u ↔
      ∀ ⦃i j : ℕ⦄, (u : Equiv.Perm ℕ) (i + 1) < (u : Equiv.Perm ℕ) i →
        (u : Equiv.Perm ℕ) (j + 1) < (u : Equiv.Perm ℕ) j → i = j := by
  simp only [IsGrassmannian, coxeterLength_mul_simpleReflection_lt_iff]

/-- The identity permutation $1 \in S_\infty$ is Grassmannian. -/
theorem isGrassmannian_one : IsGrassmannian 1 := fun _ _ hi _ ↦ by simp at hi

/-- Nontrivial positive witness for `IsGrassmannian`: every simple reflection $s_i$ is
Grassmannian. -/
theorem isGrassmannian_simpleReflection (i : ℕ) : IsGrassmannian (simpleReflection i) := by
  rw [isGrassmannian_iff]; intro a b ha hb
  simp only [coe_simpleReflection, Equiv.swap_apply_def] at ha hb
  split_ifs at ha <;> split_ifs at hb <;> omega

/-- Nontrivial negative witness for `IsGrassmannian`: $s_0 s_2$ has two distinct right descents. -/
theorem not_isGrassmannian_simpleReflection_zero_mul_two :
    ¬ IsGrassmannian (simpleReflection 0 * simpleReflection 2) := by
  rw [isGrassmannian_iff]; intro h
  have h0 : ((simpleReflection 0 * simpleReflection 2 : SymmInf) : Equiv.Perm ℕ) 1 <
      ((simpleReflection 0 * simpleReflection 2 : SymmInf) : Equiv.Perm ℕ) 0 := by
    simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_simpleReflection,
      Equiv.swap_apply_def]; decide
  have h2 : ((simpleReflection 0 * simpleReflection 2 : SymmInf) : Equiv.Perm ℕ) 3 <
      ((simpleReflection 0 * simpleReflection 2 : SymmInf) : Equiv.Perm ℕ) 2 := by
    simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_simpleReflection,
      Equiv.swap_apply_def]; decide
  exact absurd (h h0 h2) (by omega)

/-- The Grassmannian permutation $w_{\mu; m} \in S_\infty$ attached to a Young diagram $\mu$ and
a descent position $m$. -/
noncomputable def grassmannianPerm (μ : YoungDiagram) (m : ℕ) : SymmInf :=
  lehmerCodeEquiv.symm
    { support := (Finset.range m).filter fun i ↦ μ.rowLen (m - 1 - i) ≠ 0
      toFun := fun i ↦ if i < m then μ.rowLen (m - 1 - i) else 0
      mem_support_toFun := fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_range, ne_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ by rwa [ite_eq_left h1], fun h ↦ by
          by_cases hi : i < m <;> simp_all⟩ }

@[simp, grind =] theorem lehmerCode_grassmannianPerm (μ : YoungDiagram) (m i : ℕ) :
    lehmerCode (grassmannianPerm μ m) i = if i < m then μ.rowLen (m - 1 - i) else 0 := by
  simp [grassmannianPerm]

/-- For every Young diagram $\mu$ and $m \in \mathbb{N}_0$, $w_{\mu; m}$ is Grassmannian. -/
theorem isGrassmannian_grassmannianPerm (μ : YoungDiagram) (m : ℕ) :
    IsGrassmannian (grassmannianPerm μ m) := fun i j hi hj ↦ by
  have not_desc : ∀ k : ℕ, k + 1 ≠ m →
      ¬ coxeterLength (grassmannianPerm μ m * simpleReflection k) <
        coxeterLength (grassmannianPerm μ m) := fun k _ _ ↦ by
    have hle : lehmerCode (grassmannianPerm μ m) k ≤ lehmerCode (grassmannianPerm μ m) (k + 1) := by
      simp only [lehmerCode_grassmannianPerm]; rcases lt_or_ge (k + 1) m with hkm | _
      · rw [ite_eq_left (show k < m by omega), ite_eq_left hkm]; exact μ.rowLen_anti _ _ (by omega)
      · rw [ite_eq_right (show ¬ k < m by omega), ite_eq_right (show ¬ k + 1 < m by omega)]
    have := (coxeterLength_mul_simpleReflection_eq_add_one_iff_lehmerCode_le _ k).mpr hle; omega
  have := by_contra fun h ↦ not_desc i h hi; have := by_contra fun h ↦ not_desc j h hj; omega

/-- The Grassmannian permutation $w_{\mu; m}$ is strictly increasing on $\{m, m + 1, \dots\}$. -/
theorem grassmannianPerm_strictMono_ge (μ : YoungDiagram) (m : ℕ) :
    StrictMono (fun i : {i : ℕ // m ≤ i} ↦ (grassmannianPerm μ m : Equiv.Perm ℕ) i.val) :=
  fun ⟨a, ha⟩ ⟨b, _⟩ hab ↦ (lehmerCode_eq_zero_iff_forall_lt.mp
    (by simp [lehmerCode_grassmannianPerm, Nat.not_lt.mpr ha])) b hab

/-- For $i < m$, $w_{\mu; m}(i) = i + \mu_{m - 1 - i}$. -/
theorem grassmannianPerm_apply_of_lt (μ : YoungDiagram) {m i : ℕ} (hi : i < m) :
    (grassmannianPerm μ m : Equiv.Perm ℕ) i = i + μ.rowLen (m - 1 - i) := by
  set w := grassmannianPerm μ m
  have hmono_pref : ∀ a b : ℕ, a < b → b < m → (w : Equiv.Perm ℕ) a < (w : Equiv.Perm ℕ) b := by
    intro a b hab hbm; obtain ⟨k, rfl⟩ : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
    have hstep : ∀ c : ℕ, c + 1 < m → (w : Equiv.Perm ℕ) c < (w : Equiv.Perm ℕ) (c + 1) :=
      fun c hcm ↦ coxeterLength_lt_mul_simpleReflection_iff.mp <| by
        have hle : lehmerCode w c ≤ lehmerCode w (c + 1) := by
          rw [lehmerCode_grassmannianPerm, lehmerCode_grassmannianPerm,
            ite_eq_left (show c < m by omega), ite_eq_left hcm]; exact μ.rowLen_anti _ _ (by omega)
        rw [(coxeterLength_mul_simpleReflection_eq_add_one_iff_lehmerCode_le w c).mpr hle]; omega
    induction k with
    | zero => exact hstep a hbm
    | succ k ih => exact (ih (by omega) (by omega)).trans (hstep (a + (k + 1)) hbm)
  obtain ⟨N, hwN⟩ := exists_mem_symmSubgroup w
  set M := max N (m + 1)
  have hwM : w ∈ symmSubgroup M := symmSubgroup_mono (le_max_left _ _) hwN
  set S := (Finset.range M).filter fun j ↦ (w : Equiv.Perm ℕ) j < (w : Equiv.Perm ℕ) i
  have hS_card : S.card = (w : Equiv.Perm ℕ) i := by
    rw [← Finset.card_image_of_injective S (w : Equiv.Perm ℕ).injective,
      show S.image (w : Equiv.Perm ℕ) = Finset.range ((w : Equiv.Perm ℕ) i) by
        ext y; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨_, ⟨_, hj⟩, hy⟩ ↦ hy ▸ hj, fun hy ↦ ⟨((w⁻¹ : SymmInf) : Equiv.Perm ℕ) y,
          ⟨apply_lt_of_mem_symmSubgroup (inv_mem hwM)
            (hy.trans (apply_lt_of_mem_symmSubgroup hwM (by omega))), by simpa using hy⟩,
          by simp⟩⟩,
      Finset.card_range]
  have hsplit : S = Finset.range i ∪
      ((Finset.Ioo i M).filter fun j ↦ (w : Equiv.Perm ℕ) j < (w : Equiv.Perm ℕ) i) := by
    ext j; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    exact ⟨fun ⟨hjM, hjw⟩ ↦ (lt_trichotomy j i).elim Or.inl fun h ↦
      h.elim (fun he ↦ absurd (he ▸ hjw) (lt_irrefl _)) fun hij ↦ Or.inr ⟨⟨hij, hjM⟩, hjw⟩,
      fun h ↦ h.elim (fun hji ↦ ⟨by omega, hmono_pref j i hji hi⟩)
        fun ⟨⟨_, hjM⟩, hjw⟩ ↦ ⟨hjM, hjw⟩⟩
  rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      have := Finset.mem_range.mp hj1; have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj2).1).1
      omega),
    Finset.card_range, ← lehmerCode_apply_eq_card_Ioo hwM i, lehmerCode_grassmannianPerm,
    ite_eq_left hi] at hS_card
  exact hS_card.symm

/-- When $m$ is at least the number of rows of $\mu$, $\ell(w_{\mu; m}) = |\mu|$. -/
theorem coxeterLength_grassmannianPerm {μ : YoungDiagram} {m : ℕ} (hm : μ.colLen 0 ≤ m) :
    coxeterLength (grassmannianPerm μ m) = μ.card := by
  obtain ⟨N₀, hw₀⟩ := exists_mem_symmSubgroup (grassmannianPerm μ m)
  have hwN : grassmannianPerm μ m ∈ symmSubgroup (max N₀ m) :=
    symmSubgroup_mono (le_max_left _ _) hw₀
  rw [← sum_range_lehmerCode_eq_coxeterLength hwN,
    ← Finset.sum_subset (Finset.range_mono (le_max_right N₀ m)) fun i _ him ↦ by
      rw [lehmerCode_grassmannianPerm, ite_eq_right (Finset.mem_range.not.mp him)],
    YoungDiagram.card_eq_sum_range_rowLen μ hm]
  exact Finset.sum_bij (fun i _ ↦ m - 1 - i)
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun _ h₁ _ h₂ _ ↦ by have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
    (fun j hj ↦ ⟨m - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun i hi ↦ by rw [lehmerCode_grassmannianPerm, ite_eq_left (Finset.mem_range.mp hi)])

/-- The elementary cycle $c_{p, k} = s_{k-p} s_{k-p+1} \cdots s_{k-1} \in S_\infty$ for
$0 \le p \le k$ (guarded to $1$ if $k < p$). -/
def elemCyclePerm (p k : ℕ) : SymmInf := if p ≤ k then wordProd (List.Ico (k - p) k) else 1

theorem elemCyclePerm_def (p k : ℕ) :
    elemCyclePerm p k = if p ≤ k then wordProd (List.Ico (k - p) k) else 1 := rfl

@[simp] theorem elemCyclePerm_zero (k : ℕ) : elemCyclePerm 0 k = 1 := by simp [elemCyclePerm]

/-- Expansion of `elemCyclePerm p k` as a word product when $p \le k$. -/
theorem elemCyclePerm_of_le {p k : ℕ} (h : p ≤ k) :
    elemCyclePerm p k = wordProd (List.Ico (k - p) k) := ite_eq_left h

/-- Totalized guard value of `elemCyclePerm p k` when $k < p$. -/
theorem elemCyclePerm_of_gt {p k : ℕ} (h : k < p) : elemCyclePerm p k = 1 :=
  ite_eq_right (Nat.not_le.mpr h)

/-- Right multiplication of $c_{p,k}$ by its last simple reflection $s_{k-1}$ yields
$c_{p-1, k-1}$. -/
theorem elemCyclePerm_succ_right {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    elemCyclePerm p k * simpleReflection (k - 1) = elemCyclePerm (p - 1) (k - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [elemCyclePerm_of_le hpk, Nat.add_sub_cancel,
    elemCyclePerm_of_le (show p - 1 ≤ k' by omega), show k' - (p - 1) = k' + 1 - p by omega,
    List.Ico.succ_top (show k' + 1 - p ≤ k' by omega), wordProd_append, wordProd_singleton,
    mul_assoc, simpleReflection_mul_self, mul_one]

/-- Pointwise evaluation of the elementary cycle $c_{p, k}$ for $p \le k$. -/
theorem elemCyclePerm_apply_of_le {p k : ℕ} (hpk : p ≤ k) (i : ℕ) :
    (elemCyclePerm p k : Equiv.Perm ℕ) i =
      if i < k - p then i else if i < k then i + 1 else if i = k then k - p else i := by
  rw [elemCyclePerm_of_le hpk]
  simpa [Nat.sub_add_cancel hpk] using wordProd_Ico_add_apply (k - p) p i

/-- The elementary cycle $c_{p, k}$ lies in $S_{k+1}$ for $p \le k$. -/
theorem elemCyclePerm_mem_symmSubgroup {p k : ℕ} (hpk : p ≤ k) :
    elemCyclePerm p k ∈ symmSubgroup (k + 1) := by
  rw [elemCyclePerm_of_le hpk]
  exact wordProd_mem_symmSubgroup fun r hr ↦ by have := (List.Ico.mem.mp hr).2; omega

/-- For $p \le k$, the Lehmer code of $c_{p, k}$ has entry $1$ on $[k - p, k)$ and $0$ elsewhere.
-/
theorem lehmerCode_elemCyclePerm {p k : ℕ} (hpk : p ≤ k) (i : ℕ) :
    lehmerCode (elemCyclePerm p k) i = if k - p ≤ i ∧ i < k then 1 else 0 := by
  rw [lehmerCode_apply_eq_card_Ioo (elemCyclePerm_mem_symmSubgroup hpk)]
  split_ifs with hi
  · rw [show (Finset.Ioo i (k + 1)).filter (fun j ↦
        (elemCyclePerm p k : Equiv.Perm ℕ) j < (elemCyclePerm p k : Equiv.Perm ℕ) i) = {k} by
      ext j; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_singleton]
      rw [elemCyclePerm_apply_of_le hpk j, elemCyclePerm_apply_of_le hpk i]
      exact ⟨fun ⟨⟨_, _⟩, hlt⟩ ↦ by split_ifs at hlt <;> omega, fun hjk ↦ by
        subst hjk; refine ⟨⟨hi.2, Nat.lt_succ_self _⟩, ?_⟩; split_ifs <;> omega⟩,
      Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j hj
    simp only [Finset.mem_Ioo] at hj
    rw [elemCyclePerm_apply_of_le hpk j, elemCyclePerm_apply_of_le hpk i]; split_ifs <;> omega

@[simp] theorem coxeterLength_elemCyclePerm {p k : ℕ} (hpk : p ≤ k) :
    coxeterLength (elemCyclePerm p k) = p := by
  rw [← sum_range_lehmerCode_eq_coxeterLength (elemCyclePerm_mem_symmSubgroup hpk)]
  have hsum : ∑ i ∈ Finset.range (k + 1), lehmerCode (elemCyclePerm p k) i =
      ∑ i ∈ Finset.Ico (k - p) k, 1 := by
    simp_rw [lehmerCode_elemCyclePerm hpk, ← Finset.sum_filter]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsum, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]; omega

/-- Every elementary cycle $c_{p, k}$ is Grassmannian. -/
theorem isGrassmannian_elemCyclePerm (p k : ℕ) : IsGrassmannian (elemCyclePerm p k) := by
  by_cases hpk : p ≤ k
  · rw [isGrassmannian_iff]; intro a b ha hb
    rw [elemCyclePerm_apply_of_le hpk (a + 1), elemCyclePerm_apply_of_le hpk a] at ha
    rw [elemCyclePerm_apply_of_le hpk (b + 1), elemCyclePerm_apply_of_le hpk b] at hb
    split_ifs at ha <;> split_ifs at hb <;> omega
  · rw [elemCyclePerm_of_gt (Nat.lt_of_not_ge hpk)]; exact isGrassmannian_one

/-- For $1 \le p \le k$, the unique right descent of $c_{p, k}$ is $k - 1$. -/
theorem coxeterLength_elemCyclePerm_mul_simpleReflection_lt_iff {p k i : ℕ}
    (hp : 1 ≤ p) (hpk : p ≤ k) :
    coxeterLength (elemCyclePerm p k * simpleReflection i) <
      coxeterLength (elemCyclePerm p k) ↔ i = k - 1 := by
  rw [coxeterLength_mul_simpleReflection_lt_iff, elemCyclePerm_apply_of_le hpk (i + 1),
    elemCyclePerm_apply_of_le hpk i]; split_ifs <;> omega

/-- The column Young diagram $(1^p)$ with $p$ rows of length $1$. -/
def colOneDiagram (p : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.replicate p 1)
    ((List.pairwise_replicate (R := (· ≥ ·)).mpr (Or.inr le_rfl)).sortedGE)

theorem colOneDiagram_def (p : ℕ) :
    colOneDiagram p = YoungDiagram.ofRowLens (List.replicate p 1)
      ((List.pairwise_replicate (R := (· ≥ ·)).mpr (Or.inr le_rfl)).sortedGE) := rfl

@[simp, grind =] theorem rowLen_colOneDiagram (p i : ℕ) :
    (colOneDiagram p).rowLen i = if i < p then 1 else 0 := by
  rw [colOneDiagram]; split_ifs with hi
  · have hlen : i < (List.replicate p 1).length := by simpa using hi
    simpa using YoungDiagram.rowLen_ofRowLens ⟨i, hlen⟩
  · apply YoungDiagram.rowLen_eq_zero_iff.mpr
    rw [← YoungDiagram.length_rowLens,
      YoungDiagram.rowLens_length_ofRowLens fun x hx ↦ by
        rw [(List.mem_replicate.mp hx).2]; exact Nat.one_pos]
    simpa using Nat.le_of_not_lt hi

/-- For $p \le k$, the elementary cycle $c_{p, k}$ coincides with $w_{(1^p); k}$. -/
theorem elemCyclePerm_eq_grassmannianPerm {p k : ℕ} (hpk : p ≤ k) :
    elemCyclePerm p k = grassmannianPerm (colOneDiagram p) k := by
  apply lehmerCode_injective; ext i
  rw [lehmerCode_elemCyclePerm hpk, lehmerCode_grassmannianPerm, rowLen_colOneDiagram]
  split_ifs <;> omega

end GrassmannianAndCycles

end Combinatorics.DoubleSchubert
