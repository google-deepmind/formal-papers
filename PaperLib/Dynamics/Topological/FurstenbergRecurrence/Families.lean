module

public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Order.UpperLower.Basic

/-!
# Furstenberg Families and Topological $(\ell, \mathcal{A})$-Recurrence

This module develops Furstenberg families on $\mathbb{N}$ and topological
$(\ell, \mathcal{A})$-recurrence for discrete maps $f : X \to X$:
1. **Furstenberg families** (`Dynamics.IsFurstenbergFamily`): upward-closed collections avoiding
   $\emptyset$, canonical families `Dynamics.furstenbergInfinite`, `Dynamics.furstenbergCofinite`,
   and `Dynamics.furstenbergThick` (`Set.IsAddThickSet`), and $\mathcal{A}_{\mathrm{cf}} \subseteq
   \mathcal{A}_{\mathrm{th}} \subseteq \mathcal{A}_{\infty}$.
2. **$\ell$-return sets and $(\ell, \mathcal{A})$-recurrence** (`Dynamics.returnTimesL`,
   `Dynamics.IsTopologicallyLARecurrent`): monotonicity, level antitonicity, iterate closure, basis
   reduction, and equivalences with `Dynamics.IsTopologicallyRecurrent`,
   `Dynamics.IsMultiplyRecurrentSystem`, and `Dynamics.IsTopologicallyARecurrent`.
3. **Conjugacy and products** (`Dynamics.IsTopologicallyLARecurrent.of_homeomorph`,
   `Dynamics.prodMap`): conjugacy invariance, box-product return sets, projection descent, and
   nested-product reassociation.
4. **Concrete `[Nontrivial]` witnesses**: positive witnesses on $\mathrm{ZMod}\,2$ and
   $\mathbb{N} \to \mathrm{Bool}$ (noting $x \mapsto x + 1$ on discrete $\mathrm{ZMod}\,2$ fails
   $(\ell, \mathcal{A}_{\mathrm{th}})$-recurrence for $\ell \ge 1$), negative witnesses on
   $\mathbb{Z}$, and separation witnesses for `IsFurstenbergFamily`.

## Main declarations

`Dynamics.IsFurstenbergFamily`, `Dynamics.furstenbergInfinite`, `Dynamics.furstenbergCofinite`,
`Dynamics.furstenbergThick`, `Dynamics.returnTimesL`, `Dynamics.IsTopologicallyLARecurrent`,
`Dynamics.IsTopologicallyRecurrent`, `Dynamics.IsMultiplyRecurrentSystem`,
`Dynamics.IsTopologicallyARecurrent`, `Dynamics.prodMap`.

## References

* Illych Alvarez, Antoni López-Martínez, Alfred Peris, *Recurrence in collective dynamics: From
  the hyperspace to fuzzy dynamical systems*, arXiv:2406.15826 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Function Filter
open scoped Topology

section FurstenbergFamilies

/-- A Furstenberg family on $\mathbb{N}$ is an upper set under `⊆` not containing `∅`. -/
def IsFurstenbergFamily (𝒜 : Set (Set ℕ)) : Prop := IsUpperSet 𝒜 ∧ ∅ ∉ 𝒜

lemma isFurstenbergFamily_def (𝒜 : Set (Set ℕ)) :
    IsFurstenbergFamily 𝒜 = (IsUpperSet 𝒜 ∧ ∅ ∉ 𝒜) := rfl

@[simp, grind =] lemma isFurstenbergFamily_iff {𝒜 : Set (Set ℕ)} :
    IsFurstenbergFamily 𝒜 ↔ IsUpperSet 𝒜 ∧ ∅ ∉ 𝒜 := Iff.rfl

/-- Upward closure: if $A \in \mathcal{A}$ and $A \subseteq B$, then $B \in \mathcal{A}$. -/
theorem IsFurstenbergFamily.mono {𝒜 : Set (Set ℕ)} (h𝒜 : IsFurstenbergFamily 𝒜) {A B : Set ℕ}
    (hAB : A ⊆ B) (hA : A ∈ 𝒜) : B ∈ 𝒜 := h𝒜.1 hAB hA

/-- The empty set does not belong to any Furstenberg family. -/
theorem IsFurstenbergFamily.notMem_empty {𝒜 : Set (Set ℕ)} (h𝒜 : IsFurstenbergFamily 𝒜) : ∅ ∉ 𝒜 :=
  h𝒜.2

/-- A Furstenberg family is strictly smaller than `Set.univ`. -/
theorem IsFurstenbergFamily.ne_univ {𝒜 : Set (Set ℕ)} (h𝒜 : IsFurstenbergFamily 𝒜) : 𝒜 ≠ Set.univ :=
  fun h ↦ h𝒜.notMem_empty (h ▸ mem_univ ∅)

/-- The Furstenberg family $\mathcal{A}_{\infty}$ of infinite subsets of $\mathbb{N}$. -/
def furstenbergInfinite : Set (Set ℕ) := {A : Set ℕ | A.Infinite}

lemma furstenbergInfinite_def : furstenbergInfinite = {A : Set ℕ | A.Infinite} := rfl

@[simp, grind =]
lemma mem_furstenbergInfinite_iff {A : Set ℕ} : A ∈ furstenbergInfinite ↔ A.Infinite := Iff.rfl

/-- `Dynamics.furstenbergInfinite` is a Furstenberg family. -/
theorem isFurstenbergFamily_furstenbergInfinite : IsFurstenbergFamily furstenbergInfinite :=
  ⟨fun _ _ hAB hA ↦ hA.mono hAB, fun h ↦ h Set.finite_empty⟩

/-- The Furstenberg family $\mathcal{A}_{\mathrm{cf}}$ of cofinite subsets of $\mathbb{N}$. -/
def furstenbergCofinite : Set (Set ℕ) := {A : Set ℕ | Aᶜ.Finite}

lemma furstenbergCofinite_def : furstenbergCofinite = {A : Set ℕ | Aᶜ.Finite} := rfl

@[simp, grind =]
lemma mem_furstenbergCofinite_iff {A : Set ℕ} : A ∈ furstenbergCofinite ↔ Aᶜ.Finite := Iff.rfl

/-- `Dynamics.furstenbergCofinite` is a Furstenberg family. -/
theorem isFurstenbergFamily_furstenbergCofinite : IsFurstenbergFamily furstenbergCofinite :=
  ⟨fun _ _ hAB hA ↦ hA.subset (compl_subset_compl.mpr hAB),
    by rw [mem_furstenbergCofinite_iff, compl_empty]; exact Set.infinite_univ⟩

/-- The Furstenberg family $\mathcal{A}_{\mathrm{th}}$ of thick subsets of $\mathbb{N}$. -/
def furstenbergThick : Set (Set ℕ) :=
  {A : Set ℕ | ∀ ℓ : ℕ, 0 < ℓ → ∃ n ∈ A, Set.Icc n (n + ℓ) ⊆ A}

lemma furstenbergThick_def :
    furstenbergThick = {A : Set ℕ | ∀ ℓ : ℕ, 0 < ℓ → ∃ n ∈ A, Set.Icc n (n + ℓ) ⊆ A} := rfl

@[simp, grind =] lemma mem_furstenbergThick_iff {A : Set ℕ} :
    A ∈ furstenbergThick ↔ ∀ ℓ : ℕ, 0 < ℓ → ∃ n ∈ A, Set.Icc n (n + ℓ) ⊆ A := Iff.rfl

/-- `Dynamics.furstenbergThick` coincides with `{A | Set.IsAddThickSet A}`. -/
theorem furstenbergThick_eq_isAddThickSet :
    furstenbergThick = {A : Set ℕ | Set.IsAddThickSet A} := by
  ext A; simp only [mem_furstenbergThick_iff, mem_ofPred_eq, Set.isAddThickSet_iff]
  refine ⟨fun h F ↦ ?_, fun h ℓ _ ↦ ?_⟩
  · obtain ⟨n, _, hn⟩ := h (F.sup id + 1) (Nat.succ_pos _)
    exact ⟨n, fun t ht ↦ hn ⟨Nat.le_add_left n t, by
      have hle : t ≤ F.sup id + 1 := (Finset.le_sup (f := id) ht).trans (Nat.le_succ _); omega⟩⟩
  · obtain ⟨n, hn⟩ := h (Finset.Icc 0 ℓ)
    exact ⟨n, by simpa using hn 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le ℓ⟩), fun k ⟨h1, h2⟩ ↦ by
      simpa [Nat.sub_add_cancel h1] using hn (k - n) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)⟩

/-- `Dynamics.furstenbergThick` is a Furstenberg family. -/
theorem isFurstenbergFamily_furstenbergThick : IsFurstenbergFamily furstenbergThick := by
  rw [furstenbergThick_eq_isAddThickSet]
  exact ⟨fun _ _ hAB hA ↦ hA.mono hAB, Set.not_isAddThickSet_empty⟩

/-- Every cofinite subset of $\mathbb{N}$ is thick. -/
theorem furstenbergCofinite_subset_furstenbergThick : furstenbergCofinite ⊆ furstenbergThick := by
  intro A hA; rw [mem_furstenbergCofinite_iff] at hA; rw [mem_furstenbergThick_iff]; intro ℓ _
  let N : ℕ := hA.toFinset.sup id + 1
  have hge : ∀ m : ℕ, N ≤ m → m ∈ A := fun m hm ↦ by
    by_contra hmA; have h := Finset.le_sup (f := id) (hA.mem_toFinset.mpr hmA); change m ≤ _ at h
    omega
  exact ⟨N, hge N le_rfl, fun k hk ↦ hge k hk.1⟩

/-- Every thick subset of $\mathbb{N}$ is infinite. -/
theorem furstenbergThick_subset_furstenbergInfinite : furstenbergThick ⊆ furstenbergInfinite := by
  intro A hA; rw [mem_furstenbergThick_iff] at hA; rw [mem_furstenbergInfinite_iff]
  refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
  obtain ⟨n, _, hn⟩ := hA (M + 1) (Nat.succ_pos _)
  exact absurd (hM (hn ⟨Nat.le_add_right n _, le_rfl⟩)) (by omega)

end FurstenbergFamilies

section ReturnTimesL

variable {X : Type*}

/-- The $\ell$-return set $\{n \in \mathbb{N} \mid \bigcap_{j \le \ell} f^{-[jn]}(U) \neq
\emptyset\}$ of $U \subseteq X$ under $f : X \to X$. -/
def returnTimesL (f : X → X) (ℓ : ℕ) (U : Set X) : Set ℕ :=
  {n : ℕ | (⋂ j ≤ ℓ, f^[j * n] ⁻¹' U).Nonempty}

lemma returnTimesL_def (f : X → X) (ℓ : ℕ) (U : Set X) :
    returnTimesL f ℓ U = {n : ℕ | (⋂ j ≤ ℓ, f^[j * n] ⁻¹' U).Nonempty} := rfl

@[simp, grind =] lemma mem_returnTimesL_iff {f : X → X} {ℓ : ℕ} {U : Set X} {n : ℕ} :
    n ∈ returnTimesL f ℓ U ↔ (⋂ j ≤ ℓ, f^[j * n] ⁻¹' U).Nonempty := Iff.rfl

/-- `Dynamics.returnTimesL` is monotone in the target subset $U \subseteq X$. -/
theorem returnTimesL_mono {f : X → X} {ℓ : ℕ} {U V : Set X} (hUV : U ⊆ V) :
    returnTimesL f ℓ U ⊆ returnTimesL f ℓ V :=
  fun _ ⟨x, hx⟩ ↦ ⟨x, mem_iInter₂.mpr fun j hj ↦ hUV (mem_iInter₂.mp hx j hj)⟩

/-- `Dynamics.returnTimesL` is antitone in the level parameter $\ell$. -/
theorem returnTimesL_anti_level {f : X → X} {ℓ₁ ℓ₂ : ℕ} {U : Set X} (hℓ : ℓ₁ ≤ ℓ₂) :
    returnTimesL f ℓ₂ U ⊆ returnTimesL f ℓ₁ U :=
  fun _ ⟨x, hx⟩ ↦ ⟨x, mem_iInter₂.mpr fun j hj ↦ mem_iInter₂.mp hx j (hj.trans hℓ)⟩

/-- Zero belongs to `Dynamics.returnTimesL` $f$ $\ell$ $U$ if and only if $U$ is nonempty. -/
theorem zero_mem_returnTimesL_iff {f : X → X} {ℓ : ℕ} {U : Set X} :
    0 ∈ returnTimesL f ℓ U ↔ U.Nonempty := by
  rw [mem_returnTimesL_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa using mem_iInter₂.mp hx 0 (Nat.zero_le ℓ)⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, mem_iInter₂.mpr fun j _ ↦ by simpa using hx⟩⟩

/-- At level $\ell = 1$, `returnTimesL f 1 U` equals `Dynamics.hittingTimes f U U`. -/
theorem returnTimesL_one_eq_hittingTimes (f : X → X) (U : Set X) :
    returnTimesL f 1 U = hittingTimes f U U := by
  ext n; rw [mem_returnTimesL_iff, mem_hittingTimes_iff_preimage]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hxU, hfxU⟩ ↦ ⟨x, mem_iInter₂.mpr fun j hj ↦ ?_⟩⟩
  · rw [mem_iInter₂] at hx
    exact ⟨x, by simpa using hx 0 (Nat.zero_le 1), by simpa using hx 1 le_rfl⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> simpa

/-- Additive closure of nested $\ell$-return times: if $y \in \bigcap_{j \le \ell}
f^{-[j n_2]}(\bigcap_{i \le \ell} f^{-[i n_1]}(U))$, then
$n_1 + n_2 \in \mathrm{returnTimesL}\,f\,\ell\,U$. -/
theorem returnTimesL_iterate_add {f : X → X} {ℓ n₁ n₂ : ℕ} {U : Set X} {y : X}
    (hy : y ∈ ⋂ j ≤ ℓ, f^[j * n₂] ⁻¹' (⋂ i ≤ ℓ, f^[i * n₁] ⁻¹' U)) :
    n₁ + n₂ ∈ returnTimesL f ℓ U := by
  refine ⟨y, mem_iInter₂.mpr fun j hj ↦ ?_⟩
  have hyjj := mem_iInter₂.mp (mem_iInter₂.mp hy j hj) j hj
  rwa [mem_preimage, ← Function.iterate_add_apply, ← mul_add] at hyjj

end ReturnTimesL

section RecurrenceEquivalences

variable {X : Type*} [TopologicalSpace X]

/-- $f : X \to X$ is topologically $(\ell, \mathcal{A})$-recurrent if `Dynamics.returnTimesL` $f$
$\ell$ $U \in \mathcal{A}$ for every nonempty open $U \subseteq X$. -/
def IsTopologicallyLARecurrent (f : X → X) (ℓ : ℕ) (𝒜 : Set (Set ℕ)) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → returnTimesL f ℓ U ∈ 𝒜

lemma isTopologicallyLARecurrent_def (f : X → X) (ℓ : ℕ) (𝒜 : Set (Set ℕ)) :
    IsTopologicallyLARecurrent f ℓ 𝒜 =
      (∀ U : Set X, IsOpen U → U.Nonempty → returnTimesL f ℓ U ∈ 𝒜) := rfl

@[simp, grind =] lemma isTopologicallyLARecurrent_iff {f : X → X} {ℓ : ℕ} {𝒜 : Set (Set ℕ)} :
    IsTopologicallyLARecurrent f ℓ 𝒜 ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → returnTimesL f ℓ U ∈ 𝒜 := Iff.rfl

/-- Basis criterion for `Dynamics.IsTopologicallyLARecurrent` when $\mathcal{A}$ is an upper set. -/
theorem IsTopologicallyLARecurrent.of_basis {f : X → X} {ℓ : ℕ} {𝒜 : Set (Set ℕ)}
    {ℬ : Set (Set X)} (h𝒜 : IsUpperSet 𝒜) (hℬ : TopologicalSpace.IsTopologicalBasis ℬ)
    (h : ∀ B ∈ ℬ, B.Nonempty → returnTimesL f ℓ B ∈ 𝒜) : IsTopologicallyLARecurrent f ℓ 𝒜 :=
  fun _ hUo ⟨_, hxU⟩ ↦ let ⟨B, hBℬ, hxB, hBU⟩ := hℬ.exists_subset_of_mem_open hxU hUo
    h𝒜 (returnTimesL_mono hBU) (h B hBℬ ⟨_, hxB⟩)

/-- Monotonicity of topological $(\ell, \mathcal{A})$-recurrence in $\mathcal{A}$. -/
theorem IsTopologicallyLARecurrent.mono_family {f : X → X} {ℓ : ℕ} {𝒜 ℬ : Set (Set ℕ)}
    (hf : IsTopologicallyLARecurrent f ℓ 𝒜) (h𝒜ℬ : 𝒜 ⊆ ℬ) : IsTopologicallyLARecurrent f ℓ ℬ :=
  fun U hUo hUne ↦ h𝒜ℬ (hf U hUo hUne)

/-- Antitonicity of topological $(\ell, \mathcal{A})$-recurrence in $\ell$ for upper sets. -/
theorem IsTopologicallyLARecurrent.anti_level {f : X → X} {ℓ₁ ℓ₂ : ℕ} {𝒜 : Set (Set ℕ)}
    (hf : IsTopologicallyLARecurrent f ℓ₂ 𝒜) (h𝒜 : IsUpperSet 𝒜) (hℓ : ℓ₁ ≤ ℓ₂) :
    IsTopologicallyLARecurrent f ℓ₁ 𝒜 :=
  fun U hUo hUne ↦ h𝒜 (returnTimesL_anti_level hℓ) (hf U hUo hUne)

/-- $f : X \to X$ is topologically recurrent if every nonempty open $U \subseteq X$ satisfies
$f^{[n]}(U) \cap U \neq \emptyset$ for some $n > 0$. -/
def IsTopologicallyRecurrent (f : X → X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 0 < n ∧ (f^[n] '' U ∩ U).Nonempty

lemma isTopologicallyRecurrent_def (f : X → X) : IsTopologicallyRecurrent f =
    ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 0 < n ∧ (f^[n] '' U ∩ U).Nonempty := rfl

@[simp, grind =] lemma isTopologicallyRecurrent_iff {f : X → X} : IsTopologicallyRecurrent f ↔
    ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 0 < n ∧ (f^[n] '' U ∩ U).Nonempty := Iff.rfl

private lemma returnTimesL_infinite_of_forall_pos {f : X → X} (hf : Continuous f) {ℓ : ℕ}
    (hrec : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 0 < n ∧ n ∈ returnTimesL f ℓ U)
    (U : Set X) (hUo : IsOpen U) (hUne : U.Nonempty) : (returnTimesL f ℓ U).Infinite := by
  have hge : ∀ k : ℕ, ∃ n ∈ returnTimesL f ℓ U, k ≤ n := by
    intro k; induction k with
    | zero => obtain ⟨n, _, hn⟩ := hrec U hUo hUne; exact ⟨n, hn, Nat.zero_le n⟩
    | succ k ih =>
      obtain ⟨n₁, ⟨x, hx⟩, _⟩ := ih
      have hVo : IsOpen (⋂ i ≤ ℓ, f^[i * n₁] ⁻¹' U) :=
        (Set.finite_le_nat ℓ).isOpen_biInter fun i _ ↦ hUo.preimage (hf.iterate (i * n₁))
      obtain ⟨n₂, _, ⟨y, hy⟩⟩ := hrec _ hVo ⟨x, hx⟩
      exact ⟨n₁ + n₂, returnTimesL_iterate_add hy, by omega⟩
  refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
  obtain ⟨n, hn, _⟩ := hge (M + 1); exact absurd (hM hn) (by omega)

/-- For continuous $f$, `IsTopologicallyRecurrent f` iff `hittingTimes f U U` is infinite for all
nonempty open $U \subseteq X$. -/
theorem isTopologicallyRecurrent_iff_infinite {f : X → X} (hf : Continuous f) :
    IsTopologicallyRecurrent f ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → (hittingTimes f U U).Infinite := by
  refine ⟨fun h U hUo hUne ↦ ?_, fun h U hUo hUne ↦ ?_⟩
  · rw [← returnTimesL_one_eq_hittingTimes]
    exact returnTimesL_infinite_of_forall_pos hf (fun V hVo hVne ↦
      let ⟨n, hn, hne⟩ := h V hVo hVne
      ⟨n, hn, by rwa [returnTimesL_one_eq_hittingTimes, mem_hittingTimes_iff]⟩) U hUo hUne
  · obtain ⟨n, hn, hne0⟩ := (h U hUo hUne).exists_notMem_finite (Set.finite_singleton 0)
    exact ⟨n, Nat.pos_of_ne_zero (by simpa using hne0), mem_hittingTimes_iff.mp hn⟩

/-- For continuous $f$, topological recurrence coincides with
$(1, \mathcal{A}_{\infty})$-recurrence. -/
theorem isTopologicallyRecurrent_iff_one_infinite {f : X → X} (hf : Continuous f) :
    IsTopologicallyRecurrent f ↔ IsTopologicallyLARecurrent f 1 furstenbergInfinite := by
  rw [isTopologicallyRecurrent_iff_infinite hf, isTopologicallyLARecurrent_iff]
  simp only [mem_furstenbergInfinite_iff, returnTimesL_one_eq_hittingTimes]

/-- $f : X \to X$ is multiply recurrent (`Dynamics.IsMultiplyRecurrentSystem`) if for every
$\ell > 0$ and nonempty open $U \subseteq X$, $\bigcap_{j \le \ell} f^{-[jn]}(U) \neq \emptyset$
for some $n > 0$. -/
def IsMultiplyRecurrentSystem (f : X → X) : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ n : ℕ, 0 < n ∧ (⋂ j ≤ ℓ, f^[j * n] ⁻¹' U).Nonempty

lemma isMultiplyRecurrentSystem_def (f : X → X) : IsMultiplyRecurrentSystem f =
    (∀ ℓ : ℕ, 0 < ℓ → ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ n : ℕ, 0 < n ∧ (⋂ j ≤ ℓ, f^[j * n] ⁻¹' U).Nonempty) := rfl

@[simp, grind =] lemma isMultiplyRecurrentSystem_iff {f : X → X} : IsMultiplyRecurrentSystem f ↔
    ∀ ℓ : ℕ, 0 < ℓ → ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ n : ℕ, 0 < n ∧ (⋂ j ≤ ℓ, f^[j * n] ⁻¹' U).Nonempty := Iff.rfl

/-- For continuous $f$, `IsMultiplyRecurrentSystem f` iff `IsTopologicallyLARecurrent f ℓ
furstenbergInfinite` for all $\ell > 0$. -/
theorem isMultiplyRecurrentSystem_iff_forall_infinite {f : X → X} (hf : Continuous f) :
    IsMultiplyRecurrentSystem f ↔
      ∀ ℓ : ℕ, 0 < ℓ → IsTopologicallyLARecurrent f ℓ furstenbergInfinite :=
  ⟨fun h ℓ hℓ U hUo hUne ↦ returnTimesL_infinite_of_forall_pos hf (h ℓ hℓ) U hUo hUne,
   fun h ℓ hℓ U hUo hUne ↦
    let ⟨n, hn, hne0⟩ := (h ℓ hℓ U hUo hUne).exists_notMem_finite (Set.finite_singleton 0)
    ⟨n, Nat.pos_of_ne_zero (by simpa using hne0), mem_returnTimesL_iff.mp hn⟩⟩

/-- $f : X \to X$ is topologically $\mathcal{A}$-recurrent if `hittingTimes f U U ∈ 𝒜` for all
nonempty open $U \subseteq X$. -/
def IsTopologicallyARecurrent (f : X → X) (𝒜 : Set (Set ℕ)) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → hittingTimes f U U ∈ 𝒜

lemma isTopologicallyARecurrent_def (f : X → X) (𝒜 : Set (Set ℕ)) : IsTopologicallyARecurrent f 𝒜 =
    (∀ U : Set X, IsOpen U → U.Nonempty → hittingTimes f U U ∈ 𝒜) := rfl

@[simp, grind =] lemma isTopologicallyARecurrent_iff {f : X → X} {𝒜 : Set (Set ℕ)} :
    IsTopologicallyARecurrent f 𝒜 ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → hittingTimes f U U ∈ 𝒜 := Iff.rfl

/-- Topological $\mathcal{A}$-recurrence coincides with $(1, \mathcal{A})$-recurrence. -/
theorem isTopologicallyARecurrent_iff_one {f : X → X} {𝒜 : Set (Set ℕ)} :
    IsTopologicallyARecurrent f 𝒜 ↔ IsTopologicallyLARecurrent f 1 𝒜 := by
  simp only [isTopologicallyARecurrent_iff, isTopologicallyLARecurrent_iff,
    returnTimesL_one_eq_hittingTimes]

end RecurrenceEquivalences

section ConjugacyAndProductMaps

private lemma returnTimesL_preimage_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → X} {g : Y → Y} (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g)
    (ℓ : ℕ) (U : Set Y) : returnTimesL g ℓ U = returnTimesL f ℓ (h ⁻¹' U) := by
  ext n; simp only [mem_returnTimesL_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨h.symm y, mem_iInter₂.mpr fun j hj ↦ ?_⟩,
    fun ⟨x, hx⟩ ↦ ⟨h x, mem_iInter₂.mpr fun j hj ↦ ?_⟩⟩
  · simpa only [mem_preimage, (hconj.iterate_right _).eq, h.apply_symm_apply] using
      mem_iInter₂.mp hy j hj
  · rw [mem_preimage, ← (hconj.iterate_right (j * n)).eq x]; exact mem_iInter₂.mp hx j hj

/-- Topological $(\ell, \mathcal{A})$-recurrence transfers along any conjugacy `h : X ≃ₜ Y`. -/
theorem IsTopologicallyLARecurrent.of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → X} {g : Y → Y} {ℓ : ℕ} {𝒜 : Set (Set ℕ)}
    (hf : IsTopologicallyLARecurrent f ℓ 𝒜) (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) :
    IsTopologicallyLARecurrent g ℓ 𝒜 := by
  intro U hUo ⟨y, hyU⟩; rw [returnTimesL_preimage_of_homeomorph h hconj ℓ U]
  exact hf (h ⁻¹' U) (hUo.preimage h.continuous) ⟨h.symm y, by simpa using hyU⟩

/-- Topological $(\ell, \mathcal{A})$-recurrence is invariant under topological conjugacy. -/
theorem isTopologicallyLARecurrent_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → X} {g : Y → Y} {ℓ : ℕ} {𝒜 : Set (Set ℕ)}
    (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) :
    IsTopologicallyLARecurrent f ℓ 𝒜 ↔ IsTopologicallyLARecurrent g ℓ 𝒜 :=
  ⟨fun hf ↦ hf.of_homeomorph h hconj,
    fun hg ↦ hg.of_homeomorph h.symm (hconj.inverse_left h.left_inv h.right_inv)⟩

/-- The $N$-fold coordinatewise product map $f_{(N)}(x)_i = f(x_i)$ on `Fin N → X`. -/
def prodMap {X : Type*} (f : X → X) (N : ℕ) : (Fin N → X) → (Fin N → X) := fun x i ↦ f (x i)

lemma prodMap_def {X : Type*} (f : X → X) (N : ℕ) : prodMap f N = fun x i ↦ f (x i) := rfl

@[simp, grind =] lemma prodMap_apply {X : Type*} (f : X → X) (N : ℕ) (x : Fin N → X)
    (i : Fin N) : prodMap f N x i = f (x i) := rfl

@[simp, grind =] theorem prodMap_iterate {X : Type*} (f : X → X) (N n : ℕ) (x : Fin N → X) :
    (prodMap f N)^[n] x = fun i ↦ f^[n] (x i) := by
  induction n generalizing x with
  | zero => rfl | succ n ih => ext i; simp only [Function.iterate_succ_apply', ih, prodMap_apply]

/-- Continuity of `Dynamics.prodMap`. -/
@[continuity, fun_prop] theorem continuous_prodMap {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) (N : ℕ) : Continuous (prodMap f N) :=
  continuous_pi fun i ↦ hf.comp (continuous_apply i)

/-- On a box `Set.pi Set.univ U`, `returnTimesL (prodMap f N) ℓ` equals the coordinatewise
intersection of `returnTimesL f ℓ (U i)`. -/
theorem returnTimesL_prodMap_pi {X : Type*} (f : X → X) (N ℓ : ℕ) (U : Fin N → Set X) :
    returnTimesL (prodMap f N) ℓ (Set.pi Set.univ U) = ⋂ i : Fin N, returnTimesL f ℓ (U i) := by
  classical
  ext n; simp only [mem_returnTimesL_iff, mem_iInter]
  refine ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, mem_iInter₂.mpr fun j hj ↦ ?_⟩, fun h ↦ ?_⟩
  · have hxj := mem_iInter₂.mp hx j hj; rw [mem_preimage, prodMap_iterate] at hxj
    exact hxj i (mem_univ i)
  · choose x hx using h; refine ⟨x, mem_iInter₂.mpr fun j hj ↦ ?_⟩
    rw [mem_preimage, prodMap_iterate]; exact fun i _ ↦ mem_iInter₂.mp (hx i) j hj

/-- Projection descent: for $1 \le J \le M$ and upper set $\mathcal{A}$,
$(\ell, \mathcal{A})$-recurrence of `prodMap f M` implies that of `prodMap f J`. -/
theorem IsTopologicallyLARecurrent.prodMap_of_le {X : Type*} [TopologicalSpace X] {f : X → X}
    {ℓ J M : ℕ} {𝒜 : Set (Set ℕ)} (hfM : IsTopologicallyLARecurrent (prodMap f M) ℓ 𝒜)
    (h𝒜 : IsUpperSet 𝒜) (hJ : 1 ≤ J) (hJM : J ≤ M) :
    IsTopologicallyLARecurrent (prodMap f J) ℓ 𝒜 := by
  intro U hUo ⟨y, hyU⟩
  let proj : (Fin M → X) → (Fin J → X) := fun x i ↦ x (Fin.castLE hJM i)
  have hsemi : Function.Semiconj proj (prodMap f M) (prodMap f J) := fun _ ↦ rfl
  have hVne : (proj ⁻¹' U).Nonempty := by
    refine ⟨fun k ↦ if hk : k.val < J then y ⟨k.val, hk⟩ else y ⟨0, hJ⟩, ?_⟩
    have hpe : proj (fun k ↦ if hk : k.val < J then y ⟨k.val, hk⟩ else y ⟨0, hJ⟩) = y := by
      ext i; simp [proj, i.isLt]
    rwa [mem_preimage, hpe]
  have hsub : returnTimesL (prodMap f M) ℓ (proj ⁻¹' U) ⊆ returnTimesL (prodMap f J) ℓ U :=
    fun _ ⟨x, hx⟩ ↦ ⟨proj x, mem_iInter₂.mpr fun j hj ↦ by
      have hxj : proj ((prodMap f M)^[j * _] x) ∈ U := mem_iInter₂.mp hx j hj
      rwa [mem_preimage, ← (hsemi.iterate_right _).eq x]⟩
  exact h𝒜 hsub (hfM _ (hUo.preimage (continuous_pi fun i ↦ continuous_apply _)) hVne)

/-- Nested product reassociation: $(f_{(N)})_{(M)}$ is $(\ell, \mathcal{A})$-recurrent iff
$f_{(N \cdot M)}$ is. -/
theorem isTopologicallyLARecurrent_prodMap_mul {X : Type*} [TopologicalSpace X] (f : X → X)
    (N M ℓ : ℕ) (𝒜 : Set (Set ℕ)) :
    IsTopologicallyLARecurrent (prodMap (prodMap f N) M) ℓ 𝒜 ↔
      IsTopologicallyLARecurrent (prodMap f (N * M)) ℓ 𝒜 := by
  let e : Fin M × Fin N ≃ Fin (N * M) := (Equiv.prodComm (Fin M) (Fin N)).trans finProdFinEquiv
  let h : (Fin M → Fin N → X) ≃ₜ (Fin (N * M) → X) :=
    Homeomorph.piCurry.symm.trans (Homeomorph.piCongrLeft (Y := fun _ ↦ X) e)
  refine isTopologicallyLARecurrent_iff_of_homeomorph h fun y ↦ ?_
  ext k; obtain ⟨⟨j, i⟩, rfl⟩ := e.surjective k; dsimp only [h, Homeomorph.trans_apply]
  rw [Homeomorph.piCongrLeft_apply_apply, prodMap_apply, Homeomorph.piCongrLeft_apply_apply,
    Homeomorph.piCurry_symm_apply, Homeomorph.piCurry_symm_apply]; rfl

end ConjugacyAndProductMaps

section Witnesses

private lemma iterate_add_one_zmod_two (k : ℕ) (x : ZMod 2) :
    (fun z : ZMod 2 ↦ z + 1)^[2 * k] x = x := by
  have h2 : ∀ z : ZMod 2, (fun w : ZMod 2 ↦ w + 1)^[2] z = z := by decide
  rw [Function.iterate_mul]
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, h2]

private lemma add_one_zmod_two_ne_id : (fun x : ZMod 2 ↦ x + 1) ≠ id := by
  intro h; have h0 := congrFun h 0; revert h0; decide

/-- Positive witness on `ZMod 2`: $x \mapsto x + 1$ is $(\ell, \mathcal{A}_{\infty})$-recurrent. -/
theorem isTopologicallyLARecurrent_add_one_zmod_two_infinite (ℓ : ℕ) :
    IsTopologicallyLARecurrent (fun x : ZMod 2 ↦ x + 1) ℓ furstenbergInfinite := by
  intro U _ ⟨x, hxU⟩; rw [mem_furstenbergInfinite_iff]
  refine Set.infinite_of_injective_forall_mem (f := fun k ↦ 2 * k)
    (fun _ _ h ↦ by dsimp only at h; omega) fun k ↦ ⟨x, mem_iInter₂.mpr fun j _ ↦ ?_⟩
  rw [mem_preimage, Nat.mul_left_comm j 2 k, iterate_add_one_zmod_two]; exact hxU

/-- The translation $x \mapsto x + 1$ on `ZMod 2` is multiply recurrent. -/
theorem isMultiplyRecurrentSystem_add_one_zmod_two :
    IsMultiplyRecurrentSystem (fun x : ZMod 2 ↦ x + 1) :=
  (isMultiplyRecurrentSystem_iff_forall_infinite continuous_of_discreteTopology).mpr
    fun ℓ _ ↦ isTopologicallyLARecurrent_add_one_zmod_two_infinite ℓ

/-- The translation $x \mapsto x + 1$ on `ZMod 2` is topologically recurrent. -/
theorem isTopologicallyRecurrent_add_one_zmod_two :
    IsTopologicallyRecurrent (fun x : ZMod 2 ↦ x + 1) :=
  (isTopologicallyRecurrent_iff_one_infinite continuous_of_discreteTopology).mpr
    (isTopologicallyLARecurrent_add_one_zmod_two_infinite 1)

private lemma mem_iInter_le_zero {X : Type*} {f : X → X} {ℓ m : ℕ} {a x : X}
    (hx : x ∈ ⋂ j ≤ ℓ, f^[j * m] ⁻¹' {a}) : x = a := by
  simpa only [mem_preimage, zero_mul, Function.iterate_zero, id_eq, mem_singleton_iff] using
    (mem_iInter₂.mp hx) 0 (Nat.zero_le ℓ)

private lemma mem_iInter_le_one {X : Type*} {f : X → X} {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) {a x : X}
    (hx : x ∈ ⋂ j ≤ ℓ, f^[j * m] ⁻¹' {a}) : f^[m] x = a := by
  simpa only [mem_preimage, one_mul, mem_singleton_iff] using (mem_iInter₂.mp hx) 1 hℓ

/-- On `ZMod 2`, $x \mapsto x + 1$ fails `(ℓ, furstenbergThick)`-recurrence ($\ell \ge 1$). -/
theorem not_isTopologicallyLARecurrent_add_one_zmod_two_thick {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ¬ IsTopologicallyLARecurrent (fun x : ZMod 2 ↦ x + 1) ℓ furstenbergThick := by
  intro hrec
  obtain ⟨n, _, hn⟩ := (mem_furstenbergThick_iff.mp
    (hrec {(0 : ZMod 2)} (isOpen_discrete _) (singleton_nonempty 0))) 1 one_pos
  have heven : ∀ m ∈ returnTimesL (fun x : ZMod 2 ↦ x + 1) ℓ {(0 : ZMod 2)}, 2 ∣ m := by
    rintro m ⟨x, hx⟩; have hx0 : x = 0 := mem_iInter_le_zero hx
    have hx1 : (fun z : ZMod 2 ↦ z + 1)^[m] x = 0 := mem_iInter_le_one hℓ hx
    by_contra hm; have hdecomp : m = 2 * (m / 2) + 1 := by omega
    rw [hx0, hdecomp, Function.iterate_succ_apply', iterate_add_one_zmod_two] at hx1; revert hx1
    decide
  have h2n := heven n (hn ⟨le_rfl, Nat.le_succ n⟩)
  have h2n1 := heven (n + 1) (hn ⟨Nat.le_succ n, le_rfl⟩); omega

private lemma iterate_shift_bool (m : ℕ) (x : ℕ → Bool) (i : ℕ) :
    (fun s : ℕ → Bool ↦ fun k ↦ s (k + 1))^[m] x i = x (i + m) := by
  induction m generalizing x i with
  | zero => simp | succ m ih => rw [Function.iterate_succ_apply, ih]; simp only [Nat.add_assoc]

/-- The shift on $\mathbb{N} \to \mathrm{Bool}$ is $(\ell, \mathcal{A}_{\mathrm{cf}})$-recurrent. -/
theorem isTopologicallyLARecurrent_shift_bool_cofinite (ℓ : ℕ) :
    IsTopologicallyLARecurrent (fun s : ℕ → Bool ↦ fun k ↦ s (k + 1)) ℓ furstenbergCofinite := by
  intro U hUo ⟨a, haU⟩; rw [mem_furstenbergCofinite_iff]
  obtain ⟨I, t, ht, htU⟩ := isOpen_pi_iff.mp hUo a haU; let N : ℕ := I.sup id + 1
  refine (Set.finite_lt_nat N).subset fun n hn ↦ by_contra fun hnIio ↦ hn (mem_returnTimesL_iff.mpr
    ⟨fun k ↦ a (k % n), mem_iInter₂.mpr fun j _ ↦ htU fun i hiI ↦ ?_⟩)
  have hiN : i < N := by have hle : i ≤ I.sup id := Finset.le_sup (f := id) hiI; omega
  have hin : i < n := lt_of_lt_of_le hiN (not_lt.mp hnIio)
  rw [iterate_shift_bool, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hin]; exact (ht i hiI).2

/-- The shift on $\mathbb{N} \to \mathrm{Bool}$ is $(\ell, \mathcal{A}_{\mathrm{th}})$-recurrent. -/
theorem isTopologicallyLARecurrent_shift_bool_thick (ℓ : ℕ) :
    IsTopologicallyLARecurrent (fun s : ℕ → Bool ↦ fun k ↦ s (k + 1)) ℓ furstenbergThick :=
  (isTopologicallyLARecurrent_shift_bool_cofinite ℓ).mono_family
    furstenbergCofinite_subset_furstenbergThick

private lemma iterate_add_one_int (n : ℕ) (x : ℤ) : (fun z : ℤ ↦ z + 1)^[n] x = x + (n : ℤ) := by
  induction n with | zero => simp | succ n ih => rw [Function.iterate_succ_apply', ih]; omega

/-- On $\mathbb{Z}$, $x \mapsto x + 1$ fails `(ℓ, furstenbergInfinite)`-recurrence ($\ell > 0$). -/
theorem not_isTopologicallyLARecurrent_add_one_int {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ¬ IsTopologicallyLARecurrent (fun x : ℤ ↦ x + 1) ℓ furstenbergInfinite := by
  intro hrec
  refine ((Set.finite_singleton 0).subset fun n (hn : n ∈ returnTimesL _ _ _) ↦ ?_).not_infinite
    (mem_furstenbergInfinite_iff.mp (hrec {(0 : ℤ)} (isOpen_discrete _) (singleton_nonempty 0)))
  obtain ⟨x, hx⟩ := hn; have hx0 : x = 0 := mem_iInter_le_zero hx
  have hx1 : (fun z : ℤ ↦ z + 1)^[n] x = 0 := mem_iInter_le_one hℓ hx
  rw [iterate_add_one_int] at hx1; rw [mem_singleton_iff]; omega

/-- The translation $x \mapsto x + 1$ on $\mathbb{Z}$ is not topologically recurrent. -/
theorem not_isTopologicallyRecurrent_add_one_int : ¬ IsTopologicallyRecurrent (fun x : ℤ ↦ x + 1) :=
  (isTopologicallyRecurrent_iff_one_infinite continuous_of_discreteTopology).not.mpr
    (not_isTopologicallyLARecurrent_add_one_int one_pos)

/-- Separation witness: `{Set.univ, ∅}` is not a Furstenberg family. -/
theorem not_isFurstenbergFamily_univ_empty :
    ¬ IsFurstenbergFamily ({Set.univ, ∅} : Set (Set ℕ)) := fun h ↦ h.notMem_empty (by simp)

/-- Positive `[Nontrivial]` witness for `IsTopologicallyLARecurrent` (`furstenbergInfinite`). -/
theorem exists_nontrivial_isTopologicallyLARecurrent_infinite (ℓ : ℕ) :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X),
      Continuous f ∧ f ≠ id ∧ IsTopologicallyLARecurrent f ℓ furstenbergInfinite :=
  ⟨ZMod 2, ⟨0, 1, by decide⟩, inferInstance, fun x : ZMod 2 ↦ x + 1, continuous_of_discreteTopology,
    add_one_zmod_two_ne_id, isTopologicallyLARecurrent_add_one_zmod_two_infinite ℓ⟩

/-- Positive `[Nontrivial]` witness for `IsTopologicallyLARecurrent` (`furstenbergThick`). -/
theorem exists_nontrivial_isTopologicallyLARecurrent_thick (ℓ : ℕ) :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X),
      Continuous f ∧ f ≠ id ∧ IsTopologicallyLARecurrent f ℓ furstenbergThick :=
  ⟨ℕ → Bool, ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by cases congrFun h 0⟩, inferInstance,
    fun s k ↦ s (k + 1), continuous_pi fun k ↦ continuous_apply (k + 1),
    fun h ↦ by have h0 := congrFun (congrFun h (fun k ↦ decide (k = 0))) 0; simp at h0,
    isTopologicallyLARecurrent_shift_bool_thick ℓ⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsMultiplyRecurrentSystem` on `ZMod 2`. -/
theorem exists_nontrivial_isMultiplyRecurrentSystem :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X),
      Continuous f ∧ f ≠ id ∧ IsMultiplyRecurrentSystem f :=
  ⟨ZMod 2, ⟨0, 1, by decide⟩, inferInstance, fun x : ZMod 2 ↦ x + 1, continuous_of_discreteTopology,
    add_one_zmod_two_ne_id, isMultiplyRecurrentSystem_add_one_zmod_two⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsTopologicallyLARecurrent` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isTopologicallyLARecurrent {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X),
      Continuous f ∧ ¬ IsTopologicallyLARecurrent f ℓ furstenbergInfinite :=
  ⟨ℤ, inferInstance, inferInstance, fun x : ℤ ↦ x + 1, continuous_of_discreteTopology,
    not_isTopologicallyLARecurrent_add_one_int hℓ⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsTopologicallyRecurrent` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isTopologicallyRecurrent :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X),
      Continuous f ∧ ¬ IsTopologicallyRecurrent f :=
  ⟨ℤ, inferInstance, inferInstance, fun x : ℤ ↦ x + 1, continuous_of_discreteTopology,
    not_isTopologicallyRecurrent_add_one_int⟩

end Witnesses

end Dynamics
