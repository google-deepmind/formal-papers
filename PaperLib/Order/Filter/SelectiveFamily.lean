module

public import PaperLib.Order.Filter.RapidUltrafilter

/-!
# Partition Characterization, Diagonalization, and Families of Selective Ultrafilters

This module develops combinatorial properties of individual selective ultrafilters and countable
families of pairwise Rudin–Keisler incomparable selective ultrafilters on $\mathbb{N}$:
- the partition characterization of selective ultrafilters
  (`Ultrafilter.isSelective_iff_partition`);
- selective diagonalization producing strictly increasing sequences with range in the ultrafilter
  and diagonal membership (`Ultrafilter.IsSelective.exists_strictMono_mem`,
  `Ultrafilter.IsSelective.exists_strictMono_gt_mem`);
- pairwise Rudin–Keisler incomparability (`Ultrafilter.PairwiseRKIncomparable`), its equivalence
  with pairwise Rudin–Keisler non-equivalence on families of selective ultrafilters, distance-two
  separation for non-equivalent ultrafilters and countable families of $p$-points, and positive
  and negative witnesses;
- Tomita's disjoint intervals lemma for countably many pairwise Rudin–Keisler incomparable
  selective ultrafilters (`Ultrafilter.exists_disjoint_Icc_of_pairwiseRKIncomparable_isSelective`).

## Main declarations
- `Ultrafilter.isSelective_iff_partition`
- `Ultrafilter.IsSelective.exists_strictMono_mem`,
  `Ultrafilter.IsSelective.exists_strictMono_gt_mem`
- `Ultrafilter.PairwiseRKIncomparable`, `Ultrafilter.pairwiseRKIncomparable_def`,
  `Ultrafilter.pairwiseRKIncomparable_iff`,
  `Ultrafilter.PairwiseRKIncomparable.of_rudinKeislerEquiv`,
  `Ultrafilter.pairwiseRKIncomparable_iff_not_rudinKeislerEquiv_of_isSelective`
- `Ultrafilter.pairwiseRKIncomparable_of_subsingleton`,
  `Ultrafilter.not_pairwiseRKIncomparable_const`,
  `Ultrafilter.not_pairwiseRKIncomparable_of_exists_pure`
- `Ultrafilter.exists_mem_sep_two_of_not_rudinKeislerEquiv`,
  `Ultrafilter.exists_mem_pairwise_sep_two_of_isPPoint`
- `Ultrafilter.exists_disjoint_Icc_of_pairwiseRKIncomparable_isSelective`

## References

* J. L. J. Fuentes-Maguiña, A. H. Tomita, *Comfort's question on powers in $\mathbb Q
  ^{(2^\mathfrak c)}$ and a Wallace semigroup whose cube is countably compact*, arXiv:2210.08688
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Ultrafilter

open Function

section PartitionAndDiagonalization

private lemma isPartition_Ico_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f) (hf0 : f 0 = 0) :
    Pairwise (Disjoint on fun m : ℕ ↦ Set.Ico (f m) (f (m + 1))) ∧
      (⋃ m : ℕ, Set.Ico (f m) (f (m + 1))) = Set.univ := by
  classical
  have hlt : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ →
      Disjoint (Set.Ico (f m₁) (f (m₁ + 1))) (Set.Ico (f m₂) (f (m₂ + 1))) :=
    fun {m₁ m₂} h₁₂ ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have hle : f (m₁ + 1) ≤ f m₂ := hf.monotone (Nat.succ_le_of_lt h₁₂)
      have hx_lt : x < f (m₁ + 1) := hx₁.2
      have hx_ge : f m₂ ≤ x := hx₂.1
      omega
  refine ⟨fun m₁ m₂ hne ↦ (lt_or_gt_of_ne hne).elim hlt fun h ↦ (hlt h).symm,
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_⟩
  have hex : ∃ m : ℕ, x < f (m + 1) := ⟨x, lt_of_lt_of_le (Nat.lt_succ_self x) (hf.id_le (x + 1))⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases hm : Nat.find hex with
  | zero => rw [hf0]; exact Nat.zero_le x
  | succ k =>
    have hnot : ¬ x < f (k + 1) := Nat.find_min hex (hm.symm ▸ Nat.lt_succ_self k)
    omega

/-- Partition characterization of selective ultrafilters on $\mathbb{N}$: an ultrafilter $U$ on
$\mathbb{N}$ is selective if and only if $U$ is free and every countable partition $(P_n)_{n}$ of
$\mathbb{N}$ admits either a piece $P_m \in U$ or a selector $B \in U$ meeting each $P_n$ in at
most one point. -/
theorem isSelective_iff_partition {U : Ultrafilter ℕ} :
    U.IsSelective ↔ U.IsFree ∧ ∀ P : ℕ → Set ℕ, Pairwise (Disjoint on P) →
      (⋃ n, P n) = Set.univ → (∃ m, P m ∈ U) ∨ ∃ B ∈ U, ∀ n, (B ∩ P n).Subsingleton := by
  classical
  rw [isSelective_iff_isFree_and_forall]
  refine and_congr_right fun _ ↦ ⟨fun hsel P hdisj hcov ↦ ?_, fun hpart g ↦ ?_⟩
  · have hex : ∀ x : ℕ, ∃ n : ℕ, x ∈ P n := fun x ↦ Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
    let g : ℕ → ℕ := fun x ↦ Nat.find (hex x)
    have hg_mem : ∀ x : ℕ, x ∈ P (g x) := fun x ↦ Nat.find_spec (hex x)
    have hg_eq : ∀ {x n : ℕ}, x ∈ P n → g x = n := fun {x _} hxn ↦
      Classical.byContradiction fun hne ↦ Set.disjoint_left.mp (hdisj hne) (hg_mem x) hxn
    rcases hsel g with hbd | hinj
    · left
      have hnotnon : ¬ (U : Filter ℕ).IsNonconstantMod g :=
        fun hnon ↦ (not_isBoundedMod_iff_isNonconstantMod U g).mpr hnon hbd
      obtain ⟨m, hm⟩ := (not_isNonconstantMod_iff_exists_eventuallyEq_const U g).mp hnotnon
      exact ⟨m, Filter.mem_of_superset hm fun x hx ↦ by
        have hgx : g x = m := hx
        exact hgx ▸ hg_mem x⟩
    · right
      obtain ⟨B, hBU, hBinj⟩ := Filter.isInjMod_iff.mp hinj
      refine ⟨B, hBU, fun n x hx y hy ↦ hBinj hx.1 hy.1 ((hg_eq hx.2).trans (hg_eq hy.2).symm)⟩
  · let P : ℕ → Set ℕ := fun n ↦ g ⁻¹' {n}
    have hdisj : Pairwise (Disjoint on P) := fun m n hmn ↦
      Set.disjoint_left.mpr fun x hxm hxn ↦ hmn ((Set.mem_singleton_iff.mp hxm).symm.trans hxn)
    have hcov : (⋃ n, P n) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨g x, rfl⟩
    rcases hpart P hdisj hcov with ⟨m, hm⟩ | ⟨B, hBU, hsub⟩
    · left
      exact Filter.isBoundedMod_iff.mpr ⟨m, Filter.mem_of_superset hm fun x hx ↦
        le_of_eq (Set.mem_singleton_iff.mp hx)⟩
    · right
      exact Filter.isInjMod_iff.mpr ⟨B, hBU, fun x hx y hy hxy ↦
        hsub (g x) ⟨hx, rfl⟩ ⟨hy, hxy.symm⟩⟩

/-- **Selective Diagonalization**: for any selective ultrafilter $p$ on $\mathbb{N}$ and any
sequence $(B_n)_{n \in \mathbb{N}}$ of members of $p$, there exists a strictly increasing sequence
$a : \mathbb{N} \to \mathbb{N}$ with $\mathrm{range}(a) \in p$ and $a(n) \in B_n$ for all
$n \in \mathbb{N}$. -/
theorem IsSelective.exists_strictMono_mem {p : Ultrafilter ℕ} (hp : p.IsSelective)
    {B : ℕ → Set ℕ} (hB : ∀ n, B n ∈ p) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ Set.range a ∈ p ∧ ∀ n, a n ∈ B n := by
  classical
  obtain ⟨X, hXp, hXfin⟩ := (isPPoint_iff_pseudointersection.mp hp.isPPoint).2 B hB
  let X' : Set ℕ := X ∩ B 0
  have hX'p : X' ∈ p := Filter.inter_mem hXp (hB 0)
  have hX'fin : ∀ n : ℕ, (X' \ B n).Finite :=
    fun n ↦ (hXfin n).subset (Set.sdiff_subset_sdiff_left Set.inter_subset_left)
  let f : ℕ → ℕ := fun n ↦
    Nat.rec 0 (fun k acc ↦ max (acc + 1) ((hX'fin (k + 1)).toFinset.sup id + 1)) n
  have hf_strict : StrictMono f := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (f k)) (le_max_left _ _)
  have hf_bound : ∀ k x : ℕ, x ∈ X' \ B (k + 1) → x < f (k + 1) := fun k x hx ↦
    lt_of_le_of_lt
      (Finset.le_sup (f := id) ((Set.Finite.mem_toFinset (hX'fin (k + 1))).mpr hx))
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  let P : ℕ → Set ℕ := fun j ↦ Set.Ico (f j) (f (j + 1))
  obtain ⟨hPdisj, hPcov⟩ := isPartition_Ico_of_strictMono hf_strict rfl
  have hnot_mem : ∀ m : ℕ, P m ∉ p := fun m ↦
    (isFree_iff_notMem_of_finite p).mp hp.isFree (P m) (Set.finite_Ico (f m) (f (m + 1)))
  obtain ⟨Y₀, hY₀p, hY₀sub⟩ :=
    ((isSelective_iff_partition.mp hp).2 P hPdisj hPcov).resolve_left fun ⟨m, hm⟩ ↦ hnot_mem m hm
  let Y : Set ℕ := Y₀ ∩ X'
  have hYp : Y ∈ p := Filter.inter_mem hY₀p hX'p
  have hYinf : Y.Infinite := fun hfin ↦ (isFree_iff_notMem_of_finite p).mp hp.isFree Y hfin hYp
  let a : ℕ → ℕ := Nat.nth (· ∈ Y)
  have ha_strict : StrictMono a := Nat.nth_strictMono hYinf
  have ha_mem : ∀ n : ℕ, a n ∈ Y := fun n ↦ Nat.nth_mem_of_infinite hYinf n
  have hf_le_a : ∀ n : ℕ, f n ≤ a n := fun n ↦ by
    induction n with
    | zero => exact Nat.zero_le (a 0)
    | succ k ih =>
      by_contra! hlt
      have hlt_a : a k < a (k + 1) := ha_strict (Nat.lt_succ_self k)
      have hEq : a k = a (k + 1) := hY₀sub k
        ⟨(ha_mem k).1, ih, lt_trans hlt_a hlt⟩
        ⟨(ha_mem (k + 1)).1, le_trans ih (le_of_lt hlt_a), hlt⟩
      omega
  refine ⟨a, ha_strict, (Nat.range_nth_of_infinite hYinf).symm ▸ hYp, fun n ↦ ?_⟩
  cases n with
  | zero => exact (ha_mem 0).2.2
  | succ k =>
    by_contra hnotB
    have hlt := hf_bound k (a (k + 1)) ⟨(ha_mem (k + 1)).2, hnotB⟩
    have hle := hf_le_a (k + 1)
    omega

/-- Strict-growth corollary of selective diagonalization: for any selective ultrafilter $p$ on
$\mathbb{N}$ and any sequence $(B_n)_{n \in \mathbb{N}}$ of members of $p$, there exists a strictly
increasing sequence $a : \mathbb{N} \to \mathbb{N}$ with $\mathrm{range}(a) \in p$ and
$n < a(n) \in B_n$ for all $n \in \mathbb{N}$. -/
theorem IsSelective.exists_strictMono_gt_mem {p : Ultrafilter ℕ} (hp : p.IsSelective)
    {B : ℕ → Set ℕ} (hB : ∀ n, B n ∈ p) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ Set.range a ∈ p ∧ ∀ n, n < a n ∧ a n ∈ B n := by
  have hB' : ∀ n : ℕ, B n ∩ Set.Ioi n ∈ p :=
    fun n ↦ Filter.inter_mem (hB n) (hp.isFree.le_atTop (Filter.Ioi_mem_atTop n))
  obtain ⟨a, hmono, hrange, hmem⟩ := hp.exists_strictMono_mem hB'
  exact ⟨a, hmono, hrange, fun n ↦ ⟨(hmem n).2, (hmem n).1⟩⟩

end PartitionAndDiagonalization

section PairwiseRKIncomparability

/-- A family of ultrafilters on $\mathbb{N}$ is *pairwise Rudin–Keisler incomparable* if no two
distinct indices are comparable in the Rudin–Keisler preorder. -/
def PairwiseRKIncomparable {ι : Type*} (p : ι → Ultrafilter ℕ) : Prop :=
  Pairwise fun i j ↦ ¬ (p i).RudinKeislerLe (p j)

/-- Definitional unfolding of `Ultrafilter.PairwiseRKIncomparable`. -/
lemma pairwiseRKIncomparable_def {ι : Type*} (p : ι → Ultrafilter ℕ) :
    PairwiseRKIncomparable p = Pairwise fun i j ↦ ¬ (p i).RudinKeislerLe (p j) :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.PairwiseRKIncomparable`. -/
@[simp, grind =]
lemma pairwiseRKIncomparable_iff {ι : Type*} {p : ι → Ultrafilter ℕ} :
    PairwiseRKIncomparable p ↔ ∀ ⦃i j : ι⦄, i ≠ j → ¬ (p i).RudinKeislerLe (p j) :=
  Iff.rfl

/-- Pairwise Rudin–Keisler incomparability is invariant under pointwise Rudin–Keisler
equivalence. -/
theorem PairwiseRKIncomparable.of_rudinKeislerEquiv {ι : Type*} {p q : ι → Ultrafilter ℕ}
    (hp : PairwiseRKIncomparable p) (heq : ∀ i, (p i).RudinKeislerEquiv (q i)) :
    PairwiseRKIncomparable q :=
  fun _ _ hij hle ↦
    hp hij (((heq _).rudinKeislerLe_congr_left).mpr (((heq _).rudinKeislerLe_congr_right).mpr hle))

/-- For a family of selective ultrafilters on $\mathbb{N}$, pairwise Rudin–Keisler
incomparability is equivalent to pairwise Rudin–Keisler non-equivalence. -/
theorem pairwiseRKIncomparable_iff_not_rudinKeislerEquiv_of_isSelective {ι : Type*}
    {p : ι → Ultrafilter ℕ} (hp : ∀ i, (p i).IsSelective) :
    PairwiseRKIncomparable p ↔ Pairwise fun i j ↦ ¬ (p i).RudinKeislerEquiv (p j) :=
  ⟨fun h _ _ hij heq ↦ h hij heq.rudinKeislerLe,
    fun h i j hij hle ↦ h hij ((hp j).rudinKeislerMinimal (hp i).le_cofinite hle)⟩

/-- Positive witness for `Ultrafilter.PairwiseRKIncomparable`: every family indexed by a
subsingleton type (in particular, empty or singleton families) is vacuously pairwise
Rudin–Keisler incomparable. -/
theorem pairwiseRKIncomparable_of_subsingleton {ι : Type*} [Subsingleton ι]
    (p : ι → Ultrafilter ℕ) :
    PairwiseRKIncomparable p :=
  fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim

/-- Negative witness for `Ultrafilter.PairwiseRKIncomparable`: a constant family indexed by a
nontrivial type is never pairwise Rudin–Keisler incomparable. -/
theorem not_pairwiseRKIncomparable_const {ι : Type*} [Nontrivial ι] (U : Ultrafilter ℕ) :
    ¬ PairwiseRKIncomparable (fun _ : ι ↦ U) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact fun h ↦ h hij (rudinKeislerLe_refl U)

/-- Negative witness for `Ultrafilter.PairwiseRKIncomparable`: no family indexed by a nontrivial
type containing a principal ultrafilter is pairwise Rudin–Keisler incomparable. -/
theorem not_pairwiseRKIncomparable_of_exists_pure {ι : Type*} [Nontrivial ι]
    {p : ι → Ultrafilter ℕ} {i : ι} {n : ℕ} (hp : p i = pure n) :
    ¬ PairwiseRKIncomparable p := by
  obtain ⟨j, hji⟩ := exists_ne i
  exact fun h ↦ h hji.symm (hp ▸ rudinKeislerLe_pure n (p j))

private lemma exists_mem_compl_mem_of_ne {α : Type*} {U V : Ultrafilter α} (h : U ≠ V) :
    ∃ S : Set α, S ∈ U ∧ Sᶜ ∈ V := by
  by_contra hnot
  push Not at hnot
  apply h
  ext S
  refine ⟨fun hSU ↦ (V.mem_or_compl_mem S).resolve_right (hnot S hSU), fun hSV ↦ ?_⟩
  by_contra hnotU
  have hcU : Sᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnotU
  have hccV : Sᶜᶜ ∉ V := hnot Sᶜ hcU
  rw [compl_compl] at hccV
  exact hccV hSV

/-- Distance-two separation for Rudin–Keisler non-equivalent ultrafilters on $\mathbb{N}$: if
$\neg (p \equiv_{\mathrm{RK}} q)$, then there exist $U \in p$ and $V \in q$ such that no element
of $U$ equals or is adjacent to any element of $V$. -/
theorem exists_mem_sep_two_of_not_rudinKeislerEquiv {p q : Ultrafilter ℕ}
    (h : ¬ p.RudinKeislerEquiv q) :
    ∃ U ∈ p, ∃ V ∈ q, ∀ m ∈ U, ∀ n ∈ V, m ≠ n ∧ m + 1 ≠ n ∧ n + 1 ≠ m := by
  have hne0 : p ≠ q := fun hEq ↦ h (hEq ▸ rudinKeislerEquiv_refl p)
  have hsucc_p : (Ultrafilter.map (· + 1) p).RudinKeislerEquiv p :=
    (rudinKeislerEquiv_map_iff_isInjMod (· + 1) p).mpr
      (Filter.isInjMod_of_injective _ Nat.succ_injective)
  have hsucc_q : (Ultrafilter.map (· + 1) q).RudinKeislerEquiv q :=
    (rudinKeislerEquiv_map_iff_isInjMod (· + 1) q).mpr
      (Filter.isInjMod_of_injective _ Nat.succ_injective)
  have hne1 : Ultrafilter.map (· + 1) p ≠ q := fun hEq ↦ h (hEq ▸ hsucc_p).symm
  have hne2 : Ultrafilter.map (· + 1) q ≠ p := fun hEq ↦ h (hEq ▸ hsucc_q)
  obtain ⟨A, hAp, hAq⟩ := exists_mem_compl_mem_of_ne hne0
  obtain ⟨B, hBp, hBq⟩ := exists_mem_compl_mem_of_ne hne1
  obtain ⟨C, hCq, hCp⟩ := exists_mem_compl_mem_of_ne hne2
  refine ⟨A ∩ (· + 1) ⁻¹' B ∩ Cᶜ,
    Filter.inter_mem (Filter.inter_mem hAp (Ultrafilter.mem_map.mp hBp)) hCp,
    Aᶜ ∩ Bᶜ ∩ (· + 1) ⁻¹' C,
    Filter.inter_mem (Filter.inter_mem hAq hBq) (Ultrafilter.mem_map.mp hCq),
    fun m hm n hn ↦ ⟨fun hEq ↦ hn.1.1 (hEq ▸ hm.1.1), fun hEq ↦ hn.1.2 (hEq ▸ hm.1.2),
      fun hEq ↦ hm.2 (hEq ▸ hn.2)⟩⟩

/-- Simultaneous distance-two separation for a countable family of pairwise Rudin–Keisler
non-equivalent $p$-points on $\mathbb{N}$: there exist members $S_j \in r_j$ such that any two
elements belonging to distinct index-element pairs $(j_1, m_1) \neq (j_2, m_2)$ satisfy
$|m_1 - m_2| \ge 2$. -/
theorem exists_mem_pairwise_sep_two_of_isPPoint {r : ℕ → Ultrafilter ℕ}
    (hr : ∀ j, (r j).IsPPoint) (hneq : Pairwise fun i j ↦ ¬ (r i).RudinKeislerEquiv (r j)) :
    ∃ S : ℕ → Set ℕ, (∀ j, S j ∈ r j) ∧
      ∀ j₁ j₂ m₁ m₂, m₁ ∈ S j₁ → m₂ ∈ S j₂ → (j₁, m₁) ≠ (j₂, m₂) →
        m₁ ≠ m₂ ∧ m₁ + 1 ≠ m₂ ∧ m₂ + 1 ≠ m₁ := by
  classical
  have hpair : ∀ i j : ℕ, ∃ U ∈ r i, ∃ V ∈ r j,
      i < j → ∀ m ∈ U, ∀ n ∈ V, m ≠ n ∧ m + 1 ≠ n ∧ n + 1 ≠ m := fun i j ↦ by
    by_cases hij : i < j
    · obtain ⟨U, hU, V, hV, hsep⟩ := exists_mem_sep_two_of_not_rudinKeislerEquiv (hneq hij.ne)
      exact ⟨U, hU, V, hV, fun _ ↦ hsep⟩
    · exact ⟨Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, fun h ↦ (hij h).elim⟩
  choose U hU V hV hUV using hpair
  let F : ℕ → ℕ → Set ℕ :=
    fun i j ↦ if i < j then U i j else if j < i then V j i else Set.univ
  have hF : ∀ i j : ℕ, F i j ∈ r i := fun i j ↦ by
    dsimp only [F]
    split_ifs
    · exact hU i j
    · exact hV j i
    · exact Filter.univ_mem
  have hF_sep : ∀ {i j : ℕ}, i < j →
      ∀ m ∈ F i j, ∀ n ∈ F j i, m ≠ n ∧ m + 1 ≠ n ∧ n + 1 ≠ m := fun {i j} hij m hm n hn ↦ by
    have h1 : m ∈ U i j := by simpa only [F, ite_eq_left hij] using hm
    have h2 : n ∈ V i j := by
      simpa only [F, ite_eq_right (not_lt.mpr hij.le), ite_eq_left hij] using hn
    exact hUV i j hij m h1 n h2
  choose W hW hWfin using fun i ↦ (isPPoint_iff_pseudointersection.mp (hr i)).2 (F i) (hF i)
  let M : ℕ → ℕ := fun j ↦
    (Finset.range j).sup fun i ↦
      max ((hWfin j i).toFinset.sup id + 1) ((hWfin i j).toFinset.sup id + 2)
  have hpar : ∀ j : ℕ, ∃ t : ℕ, {m : ℕ | m % 2 = t} ∈ r j := fun j ↦ by
    have hunion : {m : ℕ | m % 2 = 0} ∪ {m : ℕ | m % 2 = 1} = Set.univ := by
      ext m; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
    rcases Ultrafilter.union_mem_iff.mp (hunion.symm ▸ Filter.univ_mem : _ ∈ r j) with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  choose t ht using hpar
  let S : ℕ → Set ℕ := fun j ↦ W j ∩ Set.Ici (M j) ∩ {m : ℕ | m % 2 = t j}
  have hsep_lt : ∀ {i j m n : ℕ}, i < j → m ∈ S i → n ∈ S j →
      m ≠ n ∧ m + 1 ≠ n ∧ n + 1 ≠ m := fun {i j m n} hij hm hn ↦ by
    have hi_mem : i ∈ Finset.range j := Finset.mem_range.mpr hij
    have hnM : M j ≤ n := hn.1.2
    have hnF : n ∈ F j i := by
      by_contra hnotF
      have hn_le : n ≤ (hWfin j i).toFinset.sup id :=
        Finset.le_sup (f := id) ((Set.Finite.mem_toFinset (hWfin j i)).mpr ⟨hn.1.1, hnotF⟩)
      have hM_ge : (hWfin j i).toFinset.sup id + 1 ≤ M j :=
        (le_max_left _ _).trans (Finset.le_sup (f := fun i ↦
          max ((hWfin j i).toFinset.sup id + 1) ((hWfin i j).toFinset.sup id + 2)) hi_mem)
      omega
    by_cases hmF : m ∈ F i j
    · exact hF_sep hij m hmF n hnF
    · have hm_le : m ≤ (hWfin i j).toFinset.sup id :=
        Finset.le_sup (f := id) ((Set.Finite.mem_toFinset (hWfin i j)).mpr ⟨hm.1.1, hmF⟩)
      have hM_ge : (hWfin i j).toFinset.sup id + 2 ≤ M j :=
        (le_max_right _ _).trans (Finset.le_sup (f := fun i ↦
          max ((hWfin j i).toFinset.sup id + 1) ((hWfin i j).toFinset.sup id + 2)) hi_mem)
      omega
  refine ⟨S, fun j ↦ Filter.inter_mem
    (Filter.inter_mem (hW j) ((hr j).isFree.le_atTop (Filter.Ici_mem_atTop (M j)))) (ht j),
    fun j₁ j₂ m₁ m₂ hm₁ hm₂ hne ↦ ?_⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact hsep_lt hlt hm₁ hm₂
  · have hm_ne : m₁ ≠ m₂ := fun hEq ↦ hne (congrArg (Prod.mk j₁) hEq)
    have hp₁ : m₁ % 2 = t j₁ := hm₁.2
    have hp₂ : m₂ % 2 = t j₁ := hm₂.2
    omega
  · obtain ⟨h1, h2, h3⟩ := hsep_lt hgt hm₂ hm₁
    exact ⟨h1.symm, h3, h2⟩

end PairwiseRKIncomparability

section DisjointIntervals

/-- **Tomita's Disjoint Intervals Lemma**: given a countable family $(p_j)_{j \in \mathbb{N}}$ of
pairwise Rudin–Keisler incomparable selective ultrafilters on $\mathbb{N}$ and strictly increasing
sequences $a_j : \mathbb{N} \to \mathbb{N}$ with $\mathrm{range}(a_j) \in p_j$ and $k < a_j(k)$,
there exists a pairwise disjoint family $(I_j)_{j \in \mathbb{N}}$ of subsets of $\mathbb{N}$ such
that $a_j'' I_j \in p_j$ for every $j$ and the closed intervals $[k, a_j(k)]$ for $k \in I_j$ and
$j \in \mathbb{N}$ are pairwise disjoint. -/
theorem exists_disjoint_Icc_of_pairwiseRKIncomparable_isSelective
    {p : ℕ → Ultrafilter ℕ} (hp : ∀ j, (p j).IsSelective)
    (hincomp : PairwiseRKIncomparable p)
    {a : ℕ → ℕ → ℕ} (ha_mono : ∀ j, StrictMono (a j))
    (ha_range : ∀ j, Set.range (a j) ∈ p j)
    (ha_gt : ∀ j k, k < a j k) :
    ∃ I : ℕ → Set ℕ,
      Pairwise (Disjoint on I) ∧
      (∀ j, (a j) '' (I j) ∈ p j) ∧
      ∀ j₁ j₂ k₁ k₂, k₁ ∈ I j₁ → k₂ ∈ I j₂ → (j₁, k₁) ≠ (j₂, k₂) →
        Disjoint (Set.Icc k₁ (a j₁ k₁)) (Set.Icc k₂ (a j₂ k₂)) := by
  classical
  let e : ℕ → ℕ → ℕ := fun j ↦ Function.invFun (a j)
  have he_left : ∀ j k : ℕ, e j (a j k) = k :=
    fun j ↦ Function.leftInverse_invFun (ha_mono j).injective
  have he_inj : ∀ j : ℕ, Set.InjOn (e j) (Set.range (a j)) := fun j ↦ by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hEq
    rw [he_left, he_left] at hEq
    exact congrArg (a j) hEq
  let q : ℕ → Ultrafilter ℕ := fun j ↦ Ultrafilter.map (e j) (p j)
  have hqp : ∀ j : ℕ, (q j).RudinKeislerEquiv (p j) :=
    fun j ↦ ⟨e j, Set.range (a j), ha_range j, he_inj j, rfl⟩
  have hq_sel : ∀ j : ℕ, (q j).IsSelective := fun j ↦ (hqp j).isSelective_iff.mpr (hp j)
  have hq_incomp : PairwiseRKIncomparable q := hincomp.of_rudinKeislerEquiv fun j ↦ (hqp j).symm
  have himage_mem : ∀ j : ℕ, ∀ {S : Set ℕ}, S ∈ q j → (a j) '' S ∈ p j := fun j {S} hS ↦ by
    refine Filter.mem_of_superset (Filter.inter_mem (ha_range j) (Ultrafilter.mem_map.mp hS)) ?_
    rintro _ ⟨⟨k, rfl⟩, hk⟩
    exact ⟨k, by simpa only [Set.mem_preimage, he_left] using hk, rfl⟩
  let h : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup fun j ↦ a j n
  have hh_gt : ∀ n : ℕ, n < h n := fun n ↦
    lt_of_lt_of_le (ha_gt 0 n)
      (Finset.le_sup (f := fun j ↦ a j n) (Finset.mem_range.mpr (Nat.succ_pos n)))
  have hh_ge : ∀ {j n : ℕ}, j ≤ n → a j n ≤ h n := fun {j n} hjn ↦
    Finset.le_sup (f := fun i ↦ a i n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
  let c : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun _ acc ↦ h acc) m
  have hc_strict : StrictMono c := strictMono_nat_of_lt_succ fun m ↦ hh_gt (c m)
  obtain ⟨_, hc_cov⟩ := isPartition_Ico_of_strictMono hc_strict rfl
  have hπ_ex : ∀ k : ℕ, ∃ m : ℕ, k ∈ Set.Ico (c m) (c (m + 1)) :=
    fun k ↦ Set.mem_iUnion.mp (hc_cov ▸ Set.mem_univ k)
  let π : ℕ → ℕ := fun k ↦ (hπ_ex k).choose
  have hπ_mem : ∀ k : ℕ, k ∈ Set.Ico (c (π k)) (c (π k + 1)) := fun k ↦ (hπ_ex k).choose_spec
  have hπ_alm : ∀ j : ℕ, (q j : Filter ℕ).IsAlmostInjMod π := fun j ↦
    Filter.isAlmostInjMod_iff.mpr ⟨Set.univ, Filter.univ_mem, fun m ↦
      (Set.finite_Ico (c m) (c (m + 1))).subset fun k ⟨_, hk⟩ ↦ (hk : π k = m) ▸ hπ_mem k⟩
  let r : ℕ → Ultrafilter ℕ := fun j ↦ Ultrafilter.map π (q j)
  have hrq : ∀ j : ℕ, (r j).RudinKeislerEquiv (q j) :=
    fun j ↦ (hq_sel j).isQPoint.rudinKeislerEquiv_map_of_isAlmostInjMod (hπ_alm j)
  have hr_sel : ∀ j : ℕ, (r j).IsSelective := fun j ↦ (hrq j).isSelective_iff.mpr (hq_sel j)
  have hr_incomp : PairwiseRKIncomparable r := hq_incomp.of_rudinKeislerEquiv fun j ↦ (hrq j).symm
  choose Y hY hY_inj using fun j ↦ Filter.isInjMod_iff.mp ((hq_sel j).isQPoint.2 π (hπ_alm j))
  obtain ⟨S, hS, hS_sep⟩ := exists_mem_pairwise_sep_two_of_isPPoint
    (fun j ↦ (hr_sel j).isPPoint)
    ((pairwiseRKIncomparable_iff_not_rudinKeislerEquiv_of_isSelective hr_sel).mp hr_incomp)
  let I : ℕ → Set ℕ := fun j ↦ Y j ∩ π ⁻¹' S j ∩ Set.Ici j
  have hI_q : ∀ j : ℕ, I j ∈ q j := fun j ↦ Filter.inter_mem
    (Filter.inter_mem (hY j) (Ultrafilter.mem_map.mp (hS j)))
    ((hq_sel j).isFree.le_atTop (Filter.Ici_mem_atTop j))
  have hbound : ∀ {j k x : ℕ}, k ∈ I j → x ∈ Set.Icc k (a j k) →
      c (π k) ≤ x ∧ x < c (π k + 2) := fun {j k x} hk hx ↦ by
    have hπk := hπ_mem k
    have hj_le : j ≤ k := hk.2
    have hkc : k < c (π k + 1) := hπk.2
    have ha_lt : a j k < a j (c (π k + 1)) := ha_mono j hkc
    have ha_le : a j (c (π k + 1)) ≤ c (π k + 2) := hh_ge (le_trans hj_le hkc.le)
    have hxk : k ≤ x := hx.1
    have hxa : x ≤ a j k := hx.2
    have hck : c (π k) ≤ k := hπk.1
    omega
  have hIcc_disj : ∀ j₁ j₂ k₁ k₂, k₁ ∈ I j₁ → k₂ ∈ I j₂ → (j₁, k₁) ≠ (j₂, k₂) →
      Disjoint (Set.Icc k₁ (a j₁ k₁)) (Set.Icc k₂ (a j₂ k₂)) :=
    fun j₁ j₂ k₁ k₂ hk₁ hk₂ hne ↦ by
      have hm_ne : (j₁, π k₁) ≠ (j₂, π k₂) := fun hEq ↦ by
        rcases Prod.mk.inj hEq with ⟨rfl, hπeq⟩
        exact hne (congrArg (Prod.mk j₁) (hY_inj j₁ hk₁.1.1 hk₂.1.1 hπeq))
      obtain ⟨h1, h2, h3⟩ := hS_sep j₁ j₂ (π k₁) (π k₂) hk₁.1.2 hk₂.1.2 hm_ne
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      obtain ⟨hb₁_lo, hb₁_hi⟩ := hbound hk₁ hx₁
      obtain ⟨hb₂_lo, hb₂_hi⟩ := hbound hk₂ hx₂
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hle : c (π k₁ + 2) ≤ c (π k₂) := hc_strict.monotone (show π k₁ + 2 ≤ π k₂ by omega)
        omega
      · have hle : c (π k₂ + 2) ≤ c (π k₁) := hc_strict.monotone (show π k₂ + 2 ≤ π k₁ by omega)
        omega
  refine ⟨I, fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_,
    fun j ↦ himage_mem j (hI_q j), hIcc_disj⟩
  exact Set.disjoint_left.mp
    (hIcc_disj j₁ j₂ k k hk₁ hk₂ fun hEq ↦ hne (congrArg Prod.fst hEq))
    ⟨le_rfl, (ha_gt j₁ k).le⟩ ⟨le_rfl, (ha_gt j₂ k).le⟩

end DisjointIntervals

end Ultrafilter
