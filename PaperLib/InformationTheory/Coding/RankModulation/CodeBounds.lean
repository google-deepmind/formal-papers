module

public import PaperLib.InformationTheory.Coding.RankModulation.KendallMetric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Kendall Permutation Codes and Singleton, Plotkin, and Binary Coset Bounds

This module defines $(n, d)$-Kendall permutation codes, maximum code size $A(n, d)$, and code rate,
and establishes the prefix-rank factorial Singleton bound, the Plotkin upper bound, and the binary
linear coset existence bound via the Chadwick–Reed isometry.

## Main definitions

* `PaperLib.Equiv.Perm.IsKendallCode`, `PaperLib.Equiv.Perm.maxKendallCodeSize`,
  `PaperLib.Equiv.Perm.kendallCodeRate`, `PaperLib.Equiv.Perm.kendallOptimalRate`:
  Kendall $\tau$-metric permutation codes, optimal code size $A(n, d)$, and normalized rates.
* `PaperLib.Equiv.Perm.prefixRankPerm`, `PaperLib.Equiv.Perm.singletonRadicand`,
  `PaperLib.Equiv.Perm.singletonRadius`: prefix relative-rank projection and Singleton bound
  parameters.
* `PaperLib.Equiv.Perm.inversionVecOfChadwickReed`, `PaperLib.Equiv.Perm.permOfChadwickReed`:
  explicit left inverse from binary Hamming space to `Equiv.Perm (Fin n)`.

## Main results

* `PaperLib.Equiv.Perm.IsKendallCode.map_mulRight`,
  `PaperLib.Equiv.Perm.exists_isKendallCode_card_eq_maxKendallCodeSize`,
  `PaperLib.Equiv.Perm.maxKendallCodeSize_eq_one_of_choose_two_lt`,
  `PaperLib.Equiv.Perm.kendallOptimalRate_nonneg`, `PaperLib.Equiv.Perm.kendallOptimalRate_le_one`:
  right-invariance, attainment, boundary values, and rate bounds.
* `PaperLib.Equiv.Perm.kendallDist_le_choose_sub_choose_of_prefixRankPerm_eq`,
  `PaperLib.Equiv.Perm.maxKendallCodeSize_le_singletonBound`,
  `PaperLib.Equiv.Perm.singletonRadius_lt_iff_sub_one_lt`: prefix-rank distance bound, factorial
  Singleton bound, and nontriviality threshold.
* `PaperLib.Equiv.Perm.maxKendallCodeSize_le_plotkin`,
  `PaperLib.Equiv.Perm.maxKendallCodeSize_le_two_mul_choose_two`: Plotkin upper bound in Kendall
  space.
* `PaperLib.Equiv.Perm.exists_isKendallCode_of_binaryLinearCode`,
  `PaperLib.Equiv.Perm.permOfChadwickReed_chadwickReedVec`: binary linear coset existence bound
  and left inverse of the Chadwick–Reed embedding.

## References

* P. Diaconis, *Group Representations in Probability and Statistics*, Institute of Mathematical
  Statistics Lecture Notes — Monograph Series, Vol. 11, 1988, DOI: `10.1214/lnms/1215467407`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, Vol. 16, North-Holland, 1977, ISBN: `0-444-85193-3`,
  DOI: `10.1016/s0924-6509(08)x7030-8`.
* A. Jiang, M. Schwartz, and J. Bruck, *Correcting Charge-Constrained Errors in the
  Rank-Modulation Scheme*, IEEE Trans. Inform. Theory **56** (2010), 2112–2120,
  DOI: `10.1109/tit.2010.2043764`.
* S. Buzaglo and T. Etzion, *Bounds on the Size of Permutation Codes With the Kendall
  $\tau$-Metric*, IEEE Trans. Inform. Theory **61** (2015), 3241–3250,
  DOI: `10.1109/tit.2015.2424701`.
-/

public section

namespace PaperLib.Equiv.Perm

open Real (log)
open _root_.Equiv _root_.Equiv.Perm

/-! ### Rank permutation codes, optimal size $A(n, d)$, and code rate -/

section CodeDefs

variable {n : ℕ}

/-- A finite subset $C \subseteq \mathfrak{S}_n$ is a rank permutation code with minimum Kendall
distance at least $d$ if every pair of distinct permutations in $C$ has Kendall distance $\ge d$. -/
@[expose]
def IsKendallCode (d : ℕ) (C : Finset (Perm (Fin n))) : Prop :=
  (C : Set (Perm (Fin n))).Pairwise fun σ π ↦ d ≤ kendallDist σ π

/-- Unfolding equation for `IsKendallCode`. -/
theorem isKendallCode_def (d : ℕ) (C : Finset (Perm (Fin n))) :
    IsKendallCode d C = (C : Set (Perm (Fin n))).Pairwise fun σ π ↦ d ≤ kendallDist σ π := rfl

@[grind =]
theorem isKendallCode_iff {d : ℕ} {C : Finset (Perm (Fin n))} :
    IsKendallCode d C ↔ ∀ σ ∈ C, ∀ π ∈ C, σ ≠ π → d ≤ kendallDist σ π := Iff.rfl

/-- The empty set is vacuously a Kendall code for every minimum distance $d$. -/
theorem isKendallCode_empty (d : ℕ) : IsKendallCode d (∅ : Finset (Perm (Fin n))) := by
  simp [isKendallCode_iff]

/-- Every singleton set of permutations is vacuously a Kendall code for every distance $d$. -/
theorem isKendallCode_singleton (d : ℕ) (σ : Perm (Fin n)) :
    IsKendallCode d ({σ} : Finset (Perm (Fin n))) := by
  simp [isKendallCode_iff]

/-- Every set of permutations is a Kendall code of minimum distance $0$. -/
theorem isKendallCode_zero (C : Finset (Perm (Fin n))) : IsKendallCode 0 C := by
  simp [isKendallCode_iff]

/-- Any subset of a Kendall code with minimum distance $d$ is a Kendall code with distance $d$. -/
theorem IsKendallCode.subset {d : ℕ} {C D : Finset (Perm (Fin n))}
    (hD : IsKendallCode d D) (hCD : C ⊆ D) : IsKendallCode d C :=
  fun _ hσ _ hπ hne ↦ hD (hCD hσ) (hCD hπ) hne

/-- Decreasing the minimum-distance threshold preserves `IsKendallCode`. -/
theorem IsKendallCode.mono_dist {d₁ d₂ : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsKendallCode d₂ C) (hd : d₁ ≤ d₂) : IsKendallCode d₁ C :=
  fun _ hσ _ hπ hne ↦ le_trans hd (hC hσ hπ hne)

/-- Right-translating a Kendall code by any permutation $\tau \in \mathfrak{S}_n$ preserves its
minimum distance and cardinality. -/
theorem IsKendallCode.map_mulRight {d : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsKendallCode d C) (τ : Perm (Fin n)) :
    IsKendallCode d (C.map (Equiv.mulRight τ).toEmbedding) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hne
  rcases Finset.mem_map.mp hσ₁ with ⟨π₁, hπ₁, rfl⟩
  rcases Finset.mem_map.mp hσ₂ with ⟨π₂, hπ₂, rfl⟩
  simp only [Equiv.coe_toEmbedding, Equiv.coe_mulRight, kendallDist_mul_right]
  exact hC hπ₁ hπ₂ (fun h ↦ hne (by simp [h]))

/-- The maximum cardinality $A(n, d)$ of a rank permutation code in $\mathfrak{S}_n$ with minimum
Kendall distance at least $d$. -/
noncomputable def maxKendallCodeSize (n d : ℕ) : ℕ :=
  sSup ((Finset.card : Finset (Perm (Fin n)) → ℕ) '' {C | IsKendallCode d C})

/-- Unfolding equation for `maxKendallCodeSize`. -/
theorem maxKendallCodeSize_def (n d : ℕ) :
    maxKendallCodeSize n d =
      sSup ((Finset.card : Finset (Perm (Fin n)) → ℕ) '' {C | IsKendallCode d C}) := by rfl

private lemma bddAbove_kendallCode_cards (n d : ℕ) :
    BddAbove ((Finset.card : Finset (Perm (Fin n)) → ℕ) '' {C | IsKendallCode d C}) := by
  refine ⟨n.factorial, ?_⟩
  rintro _ ⟨C, -, rfl⟩
  calc C.card ≤ (Finset.univ : Finset (Perm (Fin n))).card := Finset.card_le_univ C
    _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Any $(n, M, d)$ rank permutation code has size $M \le A(n, d)$. -/
theorem IsKendallCode.card_le_maxKendallCodeSize {d : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsKendallCode d C) : C.card ≤ maxKendallCodeSize n d :=
  le_csSup (bddAbove_kendallCode_cards n d) ⟨C, hC, rfl⟩

/-- The singleton `{1}` witnesses $A(n, d) \ge 1$ for all $n, d$. -/
theorem one_le_maxKendallCodeSize (n d : ℕ) : 1 ≤ maxKendallCodeSize n d := by
  simpa using (isKendallCode_singleton d (1 : Perm (Fin n))).card_le_maxKendallCodeSize

/-- Strict positivity of `maxKendallCodeSize n d` for all $n, d \in \mathbb{N}$. -/
theorem maxKendallCodeSize_pos (n d : ℕ) : 0 < maxKendallCodeSize n d :=
  lt_of_lt_of_le Nat.zero_lt_one (one_le_maxKendallCodeSize n d)

/-- $A(n, d) \le n!$ for all $n, d$. -/
theorem maxKendallCodeSize_le_factorial (n d : ℕ) : maxKendallCodeSize n d ≤ n.factorial := by
  rw [maxKendallCodeSize_def]
  refine csSup_le ⟨1, ⟨{1}, isKendallCode_singleton d 1, Finset.card_singleton 1⟩⟩ ?_
  rintro _ ⟨C, -, rfl⟩
  calc C.card ≤ (Finset.univ : Finset (Perm (Fin n))).card := Finset.card_le_univ C
    _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- There exists an optimal rank permutation code attaining cardinality $A(n, d)$. -/
theorem exists_isKendallCode_card_eq_maxKendallCodeSize (n d : ℕ) :
    ∃ C : Finset (Perm (Fin n)), IsKendallCode d C ∧ C.card = maxKendallCodeSize n d := by
  have hne : ((Finset.card : Finset (Perm (Fin n)) → ℕ) '' {C | IsKendallCode d C}).Nonempty :=
    ⟨1, {1}, isKendallCode_singleton d 1, Finset.card_singleton 1⟩
  have hmem := Nat.sSup_mem hne (bddAbove_kendallCode_cards n d)
  rcases hmem with ⟨C, hC, hcard⟩
  exact ⟨C, hC, hcard⟩

/-- Increasing the minimum distance $d$ can only decrease $A(n, d)$. -/
theorem maxKendallCodeSize_anti (n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    maxKendallCodeSize n d₂ ≤ maxKendallCodeSize n d₁ := by
  obtain ⟨C, hC, hcard⟩ := exists_isKendallCode_card_eq_maxKendallCodeSize n d₂
  rw [← hcard]
  exact (hC.mono_dist hd).card_le_maxKendallCodeSize

@[simp, grind =]
theorem maxKendallCodeSize_zero (n : ℕ) : maxKendallCodeSize n 0 = n.factorial := by
  apply le_antisymm (maxKendallCodeSize_le_factorial n 0)
  have h := (isKendallCode_zero (Finset.univ : Finset (Perm (Fin n)))).card_le_maxKendallCodeSize
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h

@[simp, grind =]
theorem maxKendallCodeSize_one (n : ℕ) : maxKendallCodeSize n 1 = n.factorial := by
  apply le_antisymm (maxKendallCodeSize_le_factorial n 1)
  have hU : IsKendallCode 1 (Finset.univ : Finset (Perm (Fin n))) := by
    intro σ _ π _ hne
    exact Nat.pos_of_ne_zero (mt kendallDist_eq_zero_iff.mp hne)
  have h := hU.card_le_maxKendallCodeSize
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h

/-- When $d > \binom{n}{2}$, no two distinct permutations in $\mathfrak{S}_n$ have distance $\ge d$,
so $A(n, d) = 1$. -/
theorem maxKendallCodeSize_eq_one_of_choose_two_lt {n d : ℕ} (hd : n.choose 2 < d) :
    maxKendallCodeSize n d = 1 := by
  apply le_antisymm _ (one_le_maxKendallCodeSize n d)
  obtain ⟨C, hC, hcard⟩ := exists_isKendallCode_card_eq_maxKendallCodeSize n d
  rw [← hcard]
  by_contra hgt
  have htwo : 1 < C.card := Nat.lt_of_not_ge hgt
  obtain ⟨σ, hσ, π, hπ, hne⟩ := Finset.one_lt_card.mp htwo
  have hdist := hC hσ hπ hne
  have hmax := kendallDist_le_choose_two σ π
  omega

/-- The rate $R(\mathcal{C}) = \frac{\ln |\mathcal{C}|}{\ln n!}$ of a rank permutation code
$\mathcal{C} \subseteq \mathfrak{S}_n$. -/
noncomputable def kendallCodeRate (C : Finset (Perm (Fin n))) : ℝ :=
  log (C.card : ℝ) / log (n.factorial : ℝ)

/-- Unfolding equation for `kendallCodeRate`. -/
theorem kendallCodeRate_def (C : Finset (Perm (Fin n))) :
    kendallCodeRate C = log (C.card : ℝ) / log (n.factorial : ℝ) := by rfl

/-- The optimal rate $\frac{\ln A(n, d)}{\ln n!}$ of rank permutation codes of minimum distance $d$
in $\mathfrak{S}_n$. -/
noncomputable def kendallOptimalRate (n d : ℕ) : ℝ :=
  log (maxKendallCodeSize n d : ℝ) / log (n.factorial : ℝ)

/-- Unfolding equation for `kendallOptimalRate`. -/
theorem kendallOptimalRate_def (n d : ℕ) :
    kendallOptimalRate n d = log (maxKendallCodeSize n d : ℝ) / log (n.factorial : ℝ) := by rfl

/-- For $n \ge 2$, the optimal Kendall code rate is nonnegative. -/
theorem kendallOptimalRate_nonneg {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    0 ≤ kendallOptimalRate n d := by
  rw [kendallOptimalRate_def]
  refine div_nonneg (Real.log_nonneg ?_) (Real.log_nonneg ?_)
  · exact_mod_cast one_le_maxKendallCodeSize n d
  · have : 2 ≤ n.factorial := Nat.factorial_le hn
    exact_mod_cast le_trans (by norm_num) this

/-- For $n \ge 2$, the optimal Kendall code rate is at most $1$. -/
theorem kendallOptimalRate_le_one {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    kendallOptimalRate n d ≤ 1 := by
  rw [kendallOptimalRate_def]
  have hfac : (1 : ℝ) < (n.factorial : ℝ) := by
    have : 2 ≤ n.factorial := Nat.factorial_le hn
    exact_mod_cast lt_of_lt_of_le (by norm_num) this
  rw [div_le_one (Real.log_pos hfac)]
  exact Real.log_le_log (by exact_mod_cast maxKendallCodeSize_pos n d)
    (by exact_mod_cast maxKendallCodeSize_le_factorial n d)

/-- Positive and negative `[Nontrivial]` witnesses for `IsKendallCode 3` of cardinality at least
$2$ on `Perm (Fin 3)`. -/
private theorem isKendallCode_witnesses_fin_three :
    (∃ C : Finset (Perm (Fin 3)), 2 ≤ C.card ∧ IsKendallCode 3 C) ∧
      (∃ C : Finset (Perm (Fin 3)), 2 ≤ C.card ∧ ¬ IsKendallCode 3 C) := by
  refine ⟨⟨{1, Fin.revPerm}, ?_, ?_⟩, ⟨Finset.univ, by decide, ?_⟩⟩
  · decide
  · intro σ hσ π hπ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hσ hπ
    rcases hσ with rfl | rfl <;> rcases hπ with rfl | rfl
    · exact (hne rfl).elim
    · decide
    · decide
    · exact (hne rfl).elim
  · intro h
    have hd := h (Finset.mem_univ (1 : Perm (Fin 3)))
      (Finset.mem_univ (Equiv.swap 0 1 : Perm (Fin 3))) (by decide)
    revert hd; decide

end CodeDefs

/-! ### Section III.A: Singleton-type bound -/

section SingletonBound

/-- Prefix relative-rank projection $\phi_k : \mathfrak{S}_n \to \mathfrak{S}_k$ (`hk : k ≤ n`),
mapping $\sigma$ to the unique permutation of `Fin k` with the same pairwise relative order as
$(\sigma(0), \dots, \sigma(k - 1))$. -/
noncomputable def prefixRankPerm {n k : ℕ} (hk : k ≤ n) (σ : Perm (Fin n)) : Perm (Fin k) :=
  let S : Finset (Fin n) := Finset.univ.image (fun i : Fin k ↦ σ (Fin.castLE hk i))
  have hS : S.card = k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.castLE_injective hk (σ.injective h)),
      Finset.card_univ, Fintype.card_fin]
  let e := S.orderIsoOfFin hS
  Equiv.ofBijective
    (fun i : Fin k ↦ e.symm ⟨σ (Fin.castLE hk i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    (Finite.injective_iff_bijective.mp fun i j hij ↦ by
      have hsub := e.symm.injective hij
      exact Fin.castLE_injective hk (σ.injective (congrArg Subtype.val hsub)))

/-- Order-equivalence characterization of `prefixRankPerm` on the first $k$ coordinates. -/
@[simp, grind =]
theorem prefixRankPerm_lt_iff {n k : ℕ} (hk : k ≤ n) (σ : Perm (Fin n)) (i j : Fin k) :
    prefixRankPerm hk σ i < prefixRankPerm hk σ j ↔
      σ (Fin.castLE hk i) < σ (Fin.castLE hk j) := by
  dsimp [prefixRankPerm]
  exact OrderIso.lt_iff_lt _

private lemma card_pair_lt_fin (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  have heq : Fintype.card {p : Fin n × Fin n // p.1 < p.2} =
      Fintype.card {s : Finset (Fin n) //
        s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2} := by
    let f : {p : Fin n × Fin n // p.1 < p.2} →
        {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2} :=
      fun p ↦ ⟨{p.val.1, p.val.2},
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair p.property.ne⟩⟩
    refine Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩
    · rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq'
      have hs : ({a₁, b₁} : Finset (Fin n)) = {a₂, b₂} := congrArg Subtype.val heq'
      have ha₁ : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := hs ▸ Finset.mem_insert_self a₁ _
      have hb₁ : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) :=
        hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
      have ha₂ : a₂ ∈ ({a₁, b₁} : Finset (Fin n)) := hs.symm ▸ Finset.mem_insert_self a₂ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁ ha₂
      rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
      · exact (lt_irrefl _ h₁).elim
      · rfl
      · exact (lt_asymm h₁ h₂).elim
      · rcases ha₂ with h | h
        · exact (lt_asymm (h ▸ h₂) h₁).elim
        · subst h; exact (lt_irrefl _ h₂).elim
    · rintro ⟨s, hs⟩
      rcases Finset.mem_powersetCard.mp hs with ⟨-, hcard2⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, rfl⟩
      · exact ⟨⟨(b, a), hgt⟩, Subtype.ext (Finset.pair_comm b a)⟩
  rw [heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- If two permutations $\sigma_1, \sigma_2 \in \mathfrak{S}_n$ have identical prefix relative
order on the first $k$ positions (`prefixRankPerm hk σ₁ = prefixRankPerm hk σ₂`), no pair within
the first $k$ positions is discordant, so
$d_\tau(\sigma_1, \sigma_2) \le \binom{n}{2} - \binom{k}{2}$. -/
theorem kendallDist_le_choose_sub_choose_of_prefixRankPerm_eq {n k : ℕ} (hk : k ≤ n)
    {σ₁ σ₂ : Perm (Fin n)} (hφ : prefixRankPerm hk σ₁ = prefixRankPerm hk σ₂) :
    kendallDist σ₁ σ₂ ≤ n.choose 2 - k.choose 2 := by
  rw [← hammingDist_chadwickReedVec, hammingDist]
  set U : Finset {p : Fin n × Fin n // p.1 < p.2} := Finset.univ
  set P : Finset {p : Fin n × Fin n // p.1 < p.2} :=
    Finset.univ.filter fun p ↦ p.val.2.val < k
  have hdisj : _root_.Disjoint
      (Finset.univ.filter fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
        chadwickReedVec σ₁ p ≠ chadwickReedVec σ₂ p) P := by
    rw [Finset.disjoint_left]
    intro ⟨⟨u, v⟩, huv⟩ hdiff hp
    have hv : v.val < k := (Finset.mem_filter.mp hp).2
    have hu : u.val < k := lt_trans (Fin.lt_def.mp huv) hv
    let iu : Fin k := ⟨u.val, hu⟩
    let iv : Fin k := ⟨v.val, hv⟩
    have hiff : σ₁ v < σ₁ u ↔ σ₂ v < σ₂ u := by
      have h₁ := prefixRankPerm_lt_iff hk σ₁ iv iu
      have h₂ := prefixRankPerm_lt_iff hk σ₂ iv iu
      rw [hφ] at h₁
      simpa [iu, iv, Fin.castLE] using h₁.symm.trans h₂
    have hd := (Finset.mem_filter.mp hdiff).2
    simp [chadwickReedVec_apply, hiff] at hd
  have hle :
      (Finset.univ.filter fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
        chadwickReedVec σ₁ p ≠ chadwickReedVec σ₂ p).card + P.card ≤ U.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hUcard : U.card = n.choose 2 := by
    rw [Finset.card_univ, card_pair_lt_fin]
  have hPcard : P.card = k.choose 2 := by
    have hbij : P.card = (Finset.univ : Finset {q : Fin k × Fin k // q.1 < q.2}).card := by
      refine Finset.card_bij
        (fun p hp ↦ ⟨(⟨p.val.1.val, lt_trans (Fin.lt_def.mp p.property)
            (Finset.mem_filter.mp hp).2⟩,
          ⟨p.val.2.val, (Finset.mem_filter.mp hp).2⟩), Fin.lt_def.mpr (Fin.lt_def.mp p.property)⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ by
          have h1 := (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).1
          have h2 := (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2
          dsimp at h1 h2
          exact Subtype.ext (Prod.ext
            (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h1))
            (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h2))))
        (fun q _ ↦ ⟨⟨(Fin.castLE hk q.val.1, Fin.castLE hk q.val.2),
          Fin.lt_def.mpr (Fin.lt_def.mp q.property)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.val.2.isLt⟩,
          Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))⟩)
    rw [hbij, Finset.card_univ, card_pair_lt_fin]
  dsimp only [U] at hle hUcard ⊢
  omega

/-- The real radicand $n(n - 1) - 2d + \frac{1}{4}$ appearing in the Kendall Singleton bound. -/
noncomputable def singletonRadicand (n d : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) - 2 * (d : ℝ) + (1 / 4 : ℝ)

/-- Unfolding equation for `singletonRadicand`. -/
theorem singletonRadicand_def (n d : ℕ) :
    singletonRadicand n d = (n : ℝ) * ((n : ℝ) - 1) - 2 * (d : ℝ) + (1 / 4 : ℝ) := by rfl

/-- The integer parameter $\lfloor \frac{3}{2} + \sqrt{n(n - 1) - 2d + \frac{1}{4}} \rfloor$ whose
factorial bounds $A(n, d)$ in the Kendall Singleton bound. -/
noncomputable def singletonRadius (n d : ℕ) : ℕ :=
  ⌊(3 / 2 : ℝ) + Real.sqrt (singletonRadicand n d)⌋₊

/-- Unfolding equation for `singletonRadius`. -/
theorem singletonRadius_def (n d : ℕ) :
    singletonRadius n d = ⌊(3 / 2 : ℝ) + Real.sqrt (singletonRadicand n d)⌋₊ := by rfl

/-- Whenever $d \le \binom{n}{2}$, the Singleton radicand is at least $\frac{1}{4} > 0$. -/
theorem one_fourth_le_singletonRadicand {n d : ℕ} (hd : d ≤ n.choose 2) :
    (1 / 4 : ℝ) ≤ singletonRadicand n d := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := Nat.choose_two_right n ▸
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hle : 2 * d ≤ n * (n - 1) := by omega
  have hreal : 2 * (d : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    rcases n with _ | m
    · have hd0 : d = 0 := by omega
      subst hd0
      simp
    · simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [Nat.add_sub_cancel] at hle
      exact_mod_cast hle
  rw [singletonRadicand_def]
  linarith

/-- Singleton-type upper bound in Kendall space: for every $d \le \binom{n}{2}$,
$A(n, d) \le \lfloor \frac{3}{2} + \sqrt{n(n - 1) - 2d + \frac{1}{4}} \rfloor!$. -/
theorem maxKendallCodeSize_le_singletonBound {n d : ℕ} (hd₂ : d ≤ n.choose 2) :
    maxKendallCodeSize n d ≤ (singletonRadius n d).factorial := by
  set r := singletonRadius n d
  by_cases hrn : n ≤ r
  · exact le_trans (maxKendallCodeSize_le_factorial n d) (Nat.factorial_le hrn)
  · have hr_le : r ≤ n := le_of_lt (Nat.lt_of_not_ge hrn)
    obtain ⟨C, hC, hcard⟩ := exists_isKendallCode_card_eq_maxKendallCodeSize n d
    rw [← hcard]
    have hinj : Set.InjOn (prefixRankPerm hr_le) (C : Set (Perm (Fin n))) := by
      intro σ₁ hσ₁ σ₂ hσ₂ hφ
      by_contra hne
      have hd_le : d ≤ kendallDist σ₁ σ₂ := hC hσ₁ hσ₂ hne
      have hdist := kendallDist_le_choose_sub_choose_of_prefixRankPerm_eq hr_le hφ
      have : 0 ≤ (3 / 2 : ℝ) + Real.sqrt (singletonRadicand n d) := by positivity
      have hgt : (1 / 2 : ℝ) + Real.sqrt (singletonRadicand n d) < (r : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((3 / 2 : ℝ) + Real.sqrt (singletonRadicand n d))
        change (3 / 2 : ℝ) + Real.sqrt (singletonRadicand n d) < (r : ℝ) + 1 at hlt
        linarith
      have hrad_nonneg : 0 ≤ singletonRadicand n d :=
        le_trans (by norm_num) (one_fourth_le_singletonRadicand hd₂)
      have hsq : singletonRadicand n d < ((r : ℝ) - 1 / 2) ^ 2 := by
        have : Real.sqrt (singletonRadicand n d) < (r : ℝ) - 1 / 2 := by linarith
        have hpos_r : 0 ≤ Real.sqrt (singletonRadicand n d) := Real.sqrt_nonneg _
        nlinarith [Real.sq_sqrt hrad_nonneg]
      have hchoose_two : ∀ a : ℕ, 2 * (a.choose 2 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := fun a ↦ by
        have h2 : 2 * a.choose 2 = a * (a - 1) := Nat.choose_two_right a ▸
          Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd
        rcases a with _ | m
        · simp
        · rw [Nat.add_sub_cancel] at h2
          simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          exact_mod_cast h2
      have hchoose_n := hchoose_two n
      have hchoose_r := hchoose_two r
      have hcomb : d + r.choose 2 ≤ n.choose 2 := by
        have hk_le_n : r.choose 2 ≤ n.choose 2 := Nat.choose_mono 2 hr_le
        omega
      have hcomb_real : (d : ℝ) + (r.choose 2 : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast hcomb
      rw [singletonRadicand_def] at hsq
      linarith
    have hcard_le : C.card ≤ Fintype.card (Perm (Fin r)) := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_univ _
    rwa [Fintype.card_perm, Fintype.card_fin] at hcard_le

/-- The Singleton bound is strictly nontrivial (`singletonRadius n d < n`) if and only if
$n - 1 < d$. -/
theorem singletonRadius_lt_iff_sub_one_lt {n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ n.choose 2) :
    singletonRadius n d < n ↔ n - 1 < d := by
  rw [singletonRadius_def]
  have hpos : 0 ≤ (3 / 2 : ℝ) + Real.sqrt (singletonRadicand n d) := by positivity
  rw [Nat.floor_lt hpos]
  have hrad_nonneg : 0 ≤ singletonRadicand n d :=
    le_trans (by norm_num) (one_fourth_le_singletonRadicand hd)
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  constructor
  · intro hlt
    have : Real.sqrt (singletonRadicand n d) < (n : ℝ) - 3 / 2 := by linarith
    have : 0 ≤ (n : ℝ) - 3 / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsq : singletonRadicand n d < ((n : ℝ) - 3 / 2) ^ 2 := by
      nlinarith [Real.sq_sqrt hrad_nonneg, Real.sqrt_nonneg (singletonRadicand n d)]
    rw [singletonRadicand_def] at hsq
    have hgt : (n : ℝ) - 1 < (d : ℝ) := by nlinarith
    rw [← hn_sub] at hgt
    exact_mod_cast hgt
  · intro hgt
    have hle : n ≤ d := by omega
    have hreal : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle
    have hn32 : 0 < (n : ℝ) - 3 / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsq : singletonRadicand n d < ((n : ℝ) - 3 / 2) ^ 2 := by
      rw [singletonRadicand_def]; nlinarith
    have hsqrt : Real.sqrt (singletonRadicand n d) < (n : ℝ) - 3 / 2 := by
      by_contra hge
      have : (n : ℝ) - 3 / 2 ≤ Real.sqrt (singletonRadicand n d) := not_lt.mp hge
      nlinarith [Real.sq_sqrt hrad_nonneg]
    linarith

end SingletonBound

/-! ### Section III.D: Plotkin bound and binary linear code coset bound -/

section HammingSpaceBounds

/-- Plotkin upper bound in Kendall space: whenever $2d > \binom{n}{2}$,
$A(n, d) \le \frac{2d}{2d - \binom{n}{2}}$. -/
theorem maxKendallCodeSize_le_plotkin {n d : ℕ} (hd : n.choose 2 < 2 * d) :
    (maxKendallCodeSize n d : ℝ) ≤ (2 * d : ℝ) / (2 * (d : ℝ) - (n.choose 2 : ℝ)) := by
  obtain ⟨C, hC, hcard⟩ := exists_isKendallCode_card_eq_maxKendallCodeSize n d
  rw [← hcard]
  have hMpos : 0 < C.card := hcard ▸ maxKendallCodeSize_pos n d
  -- Double-count ordered pairwise Hamming distances in the Chadwick–Reed image of `C`:
  let ι := {p : Fin n × Fin n // p.1 < p.2}
  have hlower : C.card * (C.card - 1) * d ≤
      ∑ σ ∈ C, ∑ π ∈ C, hammingDist (chadwickReedVec σ) (chadwickReedVec π) := by
    have hrow : ∀ σ ∈ C, (C.card - 1) * d ≤
        ∑ π ∈ C, hammingDist (chadwickReedVec σ) (chadwickReedVec π) := by
      intro σ hσ
      rw [← Finset.sum_erase_add _ _ hσ, hammingDist_self, add_zero]
      have hcard_er : (C.erase σ).card = C.card - 1 := Finset.card_erase_of_mem hσ
      rw [← hcard_er, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun π hπ ↦ ?_
      rw [hammingDist_chadwickReedVec]
      exact hC hσ (Finset.mem_of_mem_erase hπ) (Finset.ne_of_mem_erase hπ).symm
    calc C.card * (C.card - 1) * d = ∑ _σ ∈ C, (C.card - 1) * d := by
          rw [Finset.sum_const, smul_eq_mul, mul_assoc]
      _ ≤ ∑ σ ∈ C, ∑ π ∈ C, hammingDist (chadwickReedVec σ) (chadwickReedVec π) :=
          Finset.sum_le_sum hrow
  have hupper :
      2 * (∑ σ ∈ C, ∑ π ∈ C, hammingDist (chadwickReedVec σ) (chadwickReedVec π)) ≤
        n.choose 2 * (C.card * C.card) := by
    have hswap : (∑ σ ∈ C, ∑ π ∈ C, hammingDist (chadwickReedVec σ) (chadwickReedVec π)) =
        ∑ p : ι, ∑ σ ∈ C, ∑ π ∈ C,
          (if chadwickReedVec σ p ≠ chadwickReedVec π p then 1 else 0) := by
      simp_rw [hammingDist, Finset.card_filter]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hcoord : ∀ p : ι,
        2 * (∑ σ ∈ C, ∑ π ∈ C, if chadwickReedVec σ p ≠ chadwickReedVec π p then 1 else 0) ≤
          C.card * C.card := by
      intro p
      set a := (C.filter fun σ ↦ chadwickReedVec σ p = 0).card
      set b := (C.filter fun σ ↦ chadwickReedVec σ p ≠ 0).card
      have hab : a + b = C.card :=
        Finset.card_filter_add_card_filter_not (s := C)
          (fun σ : Perm (Fin n) ↦ chadwickReedVec σ p = 0)
      have hval : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 := by decide
      have hcnt : (∑ σ ∈ C, ∑ π ∈ C,
          if chadwickReedVec σ p ≠ chadwickReedVec π p then 1 else 0) = 2 * a * b := by
        rw [← Finset.sum_filter_add_sum_filter_not C (fun σ ↦ chadwickReedVec σ p = 0)]
        have h₀ : ∀ σ ∈ C.filter (fun σ ↦ chadwickReedVec σ p = 0),
            (∑ π ∈ C, if chadwickReedVec σ p ≠ chadwickReedVec π p then 1 else 0) = b := by
          intro σ hσ
          have hs := (Finset.mem_filter.mp hσ).2
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext π
          simp only [Finset.mem_filter, hs, ne_comm]
        have h₁ : ∀ σ ∈ C.filter (fun σ ↦ ¬chadwickReedVec σ p = 0),
            (∑ π ∈ C, if chadwickReedVec σ p ≠ chadwickReedVec π p then 1 else 0) = a := by
          intro σ hσ
          have hs : chadwickReedVec σ p = 1 := (hval _).mp (Finset.mem_filter.mp hσ).2
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext π
          have hiff : ((1 : ZMod 2) ≠ chadwickReedVec π p) ↔ chadwickReedVec π p = 0 := by
            generalize chadwickReedVec π p = z; revert z; decide
          simp only [Finset.mem_filter, hs, hiff]
        rw [Finset.sum_congr rfl h₀, Finset.sum_congr rfl h₁, Finset.sum_const, Finset.sum_const]
        dsimp [a, b]; ring
      rw [hcnt, ← hab]
      zify
      nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    calc ∑ p : ι, 2 * ∑ σ ∈ C, ∑ π ∈ C,
            (if chadwickReedVec σ p ≠ chadwickReedVec π p then 1 else 0)
        ≤ ∑ _p : ι, C.card * C.card := Finset.sum_le_sum fun p _ ↦ hcoord p
      _ = Fintype.card ι * (C.card * C.card) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = n.choose 2 * (C.card * C.card) := by rw [card_pair_lt_fin]
  have hcomb : 2 * (C.card * (C.card - 1) * d) ≤ n.choose 2 * (C.card * C.card) :=
    le_trans (Nat.mul_le_mul_left 2 hlower) hupper
  -- Cancel one factor of `C.card ≥ 1`:
  have hlin : C.card * (2 * d - n.choose 2) ≤ 2 * d := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hMpos.ne'
    rw [hm] at hcomb ⊢
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hcomb ⊢
    have hcomb' : (m + 1) * (2 * m * d) ≤ (m + 1) * (n.choose 2 * (m + 1)) := by nlinarith
    have hcancel := Nat.le_of_mul_le_mul_left hcomb' (Nat.succ_pos m)
    have hsub : (m + 1) * (2 * d - n.choose 2) + (m + 1) * n.choose 2 = (m + 1) * (2 * d) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hd)]
    nlinarith
  have hden_pos : 0 < 2 * (d : ℝ) - (n.choose 2 : ℝ) := by
    have : (n.choose 2 : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [le_div_iff₀ hden_pos]
  have hreal : (C.card : ℝ) * (2 * (d : ℝ) - (n.choose 2 : ℝ)) ≤ 2 * (d : ℝ) := by
    have hsub_cast : ((2 * d - n.choose 2 : ℕ) : ℝ) = 2 * (d : ℝ) - (n.choose 2 : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hd), Nat.cast_mul, Nat.cast_ofNat]
    rw [← hsub_cast]
    exact_mod_cast hlin
  exact hreal

/-- Any Kendall code with minimum distance $d > \frac{1}{2} \binom{n}{2}$ has size at most
$2 \binom{n}{2} + 1 = O(N)$. -/
theorem maxKendallCodeSize_le_two_mul_choose_two {n d : ℕ} (hd : n.choose 2 < 2 * d) :
    maxKendallCodeSize n d ≤ 2 * n.choose 2 + 1 := by
  by_cases hgt : n.choose 2 < d
  · rw [maxKendallCodeSize_eq_one_of_choose_two_lt hgt]; omega
  · have : d ≤ n.choose 2 := not_lt.mp hgt
    have hp := maxKendallCodeSize_le_plotkin hd
    have hden_ge : (1 : ℝ) ≤ 2 * (d : ℝ) - (n.choose 2 : ℝ) := by
      have : n.choose 2 + 1 ≤ 2 * d := hd
      have hcast : (n.choose 2 : ℝ) + 1 ≤ 2 * (d : ℝ) := by exact_mod_cast this
      linarith
    have hdiv : (2 * d : ℝ) / (2 * (d : ℝ) - (n.choose 2 : ℝ)) ≤ 2 * (d : ℝ) :=
      div_le_self (by positivity) hden_ge
    have hm : (maxKendallCodeSize n d : ℝ) ≤ 2 * (d : ℝ) := le_trans hp hdiv
    have hm_nat : maxKendallCodeSize n d ≤ 2 * d := by exact_mod_cast hm
    omega

/-- Binary linear coset lower bound in Kendall space: if there
exists a binary linear $[\binom{n}{2}, k, d]$ code
$A \le (\{p : \mathrm{Fin}\,n \times \mathrm{Fin}\,n // p.1 < p.2\} \to \mathrm{ZMod}\,2)$
(`Nat.card A = 2 ^ k` and every nonzero codeword has Hamming weight $\ge d$), then there exists a
rank permutation code $C \subseteq \mathfrak{S}_n$ of minimum Kendall distance $\ge d$ and size
$|C| \ge \frac{n!}{2^{\binom{n}{2} - k}}$. -/
theorem exists_isKendallCode_of_binaryLinearCode {n k d : ℕ}
    (A : Submodule (ZMod 2) ({p : Fin n × Fin n // p.1 < p.2} → ZMod 2))
    (hcardA : Nat.card A = 2 ^ k)
    (hdistA : ∀ c ∈ A, c ≠ 0 → d ≤ hammingNorm c) :
    ∃ C : Finset (Perm (Fin n)),
      IsKendallCode d C ∧
        (n.factorial : ℝ) / (2 : ℝ) ^ (n.choose 2 - k) ≤ (C.card : ℝ) := by
  classical
  let W := {p : Fin n × Fin n // p.1 < p.2} → ZMod 2
  let qmap : Perm (Fin n) → W ⧸ A := fun σ ↦ Submodule.Quotient.mk (chadwickReedVec σ)
  have hWcard : Nat.card W = 2 ^ n.choose 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, card_pair_lt_fin]
  have hlag := AddSubgroup.card_mul_index A.toAddSubgroup
  change Nat.card A * Nat.card (W ⧸ A) = Nat.card W at hlag
  rw [hcardA, hWcard] at hlag
  have hk_le : k ≤ n.choose 2 := by
    have hposQ : 0 < Nat.card (W ⧸ A) := Nat.card_pos
    have hle : 2 ^ k ≤ 2 ^ n.choose 2 := by
      calc 2 ^ k ≤ 2 ^ k * Nat.card (W ⧸ A) := Nat.le_mul_of_pos_right _ hposQ
        _ = 2 ^ n.choose 2 := hlag
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hle
  have hQcard : Fintype.card (W ⧸ A) = 2 ^ (n.choose 2 - k) := by
    rw [← Nat.card_eq_fintype_card]
    have hpow : 2 ^ k * 2 ^ (n.choose 2 - k) = 2 ^ n.choose 2 := by
      rw [← pow_add, Nat.add_sub_cancel' hk_le]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) (hlag.trans hpow.symm)
  have hsum : (∑ coset : W ⧸ A,
      (Finset.univ.filter fun σ : Perm (Fin n) ↦ qmap σ = coset).card) = n.factorial := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp [Fintype.card_perm]
  have hex : ∃ coset : W ⧸ A,
      n.factorial ≤ 2 ^ (n.choose 2 - k) *
        (Finset.univ.filter fun σ : Perm (Fin n) ↦ qmap σ = coset).card := by
    by_contra hall
    push Not at hall
    have hlt : (∑ coset : W ⧸ A,
        (Finset.univ.filter fun σ : Perm (Fin n) ↦ qmap σ = coset).card) * 2 ^ (n.choose 2 - k) <
        (∑ _coset : W ⧸ A, n.factorial) := by
      rw [Finset.sum_mul]
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun coset _ ↦ ?_
      rw [mul_comm]
      exact hall coset
    rw [hsum, Finset.sum_const, Finset.card_univ, hQcard, smul_eq_mul, mul_comm] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨coset, hcoset⟩ := hex
  refine ⟨Finset.univ.filter fun σ : Perm (Fin n) ↦ qmap σ = coset, ?_, ?_⟩
  · intro σ hσ π hπ hne
    have hq₁ := (Finset.mem_filter.mp hσ).2
    have hq₂ := (Finset.mem_filter.mp hπ).2
    have hmem : chadwickReedVec σ - chadwickReedVec π ∈ A :=
      (Submodule.Quotient.eq A).mp (hq₁.trans hq₂.symm)
    have hnez : chadwickReedVec σ - chadwickReedVec π ≠ 0 :=
      sub_ne_zero.mpr (chadwickReedVec_injective.ne hne)
    have hw := hdistA _ hmem hnez
    have hnorm : hammingNorm (chadwickReedVec σ - chadwickReedVec π) =
        hammingDist (chadwickReedVec σ) (chadwickReedVec π) := by
      simp_rw [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]
    rwa [hnorm, hammingDist_chadwickReedVec] at hw
  · rw [div_le_iff₀ (by positivity)]
    rw [mul_comm] at hcoset
    exact_mod_cast hcoset

variable {n : ℕ}

/-- Reconstructs the inversion vector of $\sigma$ directly from a binary vector $a$ in the image of
`chadwickReedVec`. -/
@[expose]
def inversionVecOfChadwickReed
    (a : {p : Fin n × Fin n // p.1 < p.2} → ZMod 2) (i : Fin (n - 1)) : Fin (i.val + 2) :=
  ⟨(Finset.univ.filter fun j : Fin (i.val + 1) ↦
      a ⟨(⟨j.val, by omega⟩, ⟨i.val + 1, by omega⟩), Fin.lt_def.mpr j.isLt⟩ ≠ 0).card, by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin (i.val + 1)))
      (fun j : Fin (i.val + 1) ↦
        a ⟨(⟨j.val, by omega⟩, ⟨i.val + 1, by omega⟩), Fin.lt_def.mpr j.isLt⟩ ≠ 0)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega⟩

/-- Unfolding equation for `inversionVecOfChadwickReed`. -/
theorem inversionVecOfChadwickReed_def
    (a : {p : Fin n × Fin n // p.1 < p.2} → ZMod 2) (i : Fin (n - 1)) :
    (inversionVecOfChadwickReed a i).val =
      (Finset.univ.filter fun j : Fin (i.val + 1) ↦
        a ⟨(⟨j.val, by omega⟩, ⟨i.val + 1, by omega⟩), Fin.lt_def.mpr j.isLt⟩ ≠ 0).card := rfl

@[simp, grind =]
theorem inversionVecOfChadwickReed_chadwickReedVec (σ : Perm (Fin n)) :
    inversionVecOfChadwickReed (chadwickReedVec σ) = inversionVec σ := by
  ext i
  rw [inversionVecOfChadwickReed_def, val_inversionVec_apply]
  refine Finset.card_bij (fun (j : Fin (i.val + 1)) _ ↦ (⟨j.val, by omega⟩ : Fin n)) ?_ ?_ ?_
  · intro j hj
    have ha := (Finset.mem_filter.mp hj).2
    simp only [chadwickReedVec_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, ha⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨hklt, hσ⟩
    refine ⟨⟨k.val, hklt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
    simp [chadwickReedVec_apply, hσ]

/-- Explicit left inverse recovering $\sigma \in \mathfrak{S}_n$ from its Chadwick–Reed vector
$\mathbf{a}_\sigma$ via `inversionVecOfChadwickReed` and `inversionVecEquiv`. -/
noncomputable def permOfChadwickReed
    (a : {p : Fin n × Fin n // p.1 < p.2} → ZMod 2) : Perm (Fin n) :=
  (inversionVecEquiv n).symm (inversionVecOfChadwickReed a)

/-- Unfolding equation for `permOfChadwickReed`. -/
theorem permOfChadwickReed_def (a : {p : Fin n × Fin n // p.1 < p.2} → ZMod 2) :
    permOfChadwickReed a = (inversionVecEquiv n).symm (inversionVecOfChadwickReed a) := by rfl

@[simp, grind =]
theorem permOfChadwickReed_chadwickReedVec (σ : Perm (Fin n)) :
    permOfChadwickReed (chadwickReedVec σ) = σ := by
  rw [permOfChadwickReed_def, inversionVecOfChadwickReed_chadwickReedVec, ← inversionVecEquiv_apply]
  exact (inversionVecEquiv n).symm_apply_apply σ

end HammingSpaceBounds

end PaperLib.Equiv.Perm
