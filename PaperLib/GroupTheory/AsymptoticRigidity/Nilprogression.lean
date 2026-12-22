module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Additive.ApproximateSubgroup
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Algebra.Group.NormalizerQuotient.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import TauCeti.GroupTheory.Nilpotent.LowerCentralSeries
import PaperLib.GroupTheory.Amenable.Elementary

/-!
# Nilprogressions, Step Nilpotency, and Approximate Subgroups

Algebraic and additive-combinatorial foundations for Gromov's polynomial growth theorem and the
Breuillard–Green–Tao structure theorem: the $1$-indexed lower central series
`Group.lowerCentralSeriesOne` and step nilpotency `Group.IsNilpotentOfStep`, finite-covering and
subgroup/coset intersection calculus for `IsApproximateSubgroup`, and formal signed-word
progressions `Group.noncommProgression`, `Group.Nilprogression`, `Group.CosetNilprogression`, and
`Group.IsCosetNilprogressionInNormalForm` over `Subgroup.normalizerQuotient`, with `[Nontrivial]`
separation witnesses on `TauCeti.HeisenbergGroup`, `Equiv.Perm (Fin 3)`, `Multiplicative ℤ`, and
`FreeGroup (Fin 2)`.

## Main declarations

* `Group.lowerCentralSeriesOne`, `Group.commutator_lowerCentralSeriesOne_le`,
  `Group.IsNilpotentOfStep`, `Group.isNilpotent_iff_exists_isNilpotentOfStep`,
  `Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep`,
  `Group.isNilpotentOfStep_two_heisenbergGroup`,
  `Group.not_isNilpotentOfStep_one_heisenbergGroup_int`,
  `Group.isVirtuallyNilpotent_perm_fin_three`, `Group.not_isVirtuallyNilpotent_freeGroup_fin_two`.
* `isApproximateSubgroup_iff_exists_finset`, `isApproximateSubgroup_iff_exists_finite`,
  `pow_subset_pow_mul_of_mul_self_subset`, `IsApproximateSubgroup.ncard_pow_le`,
  `IsApproximateSubgroup.preimage_subtype_sq`, `IsApproximateSubgroup.sq_inter_subgroup`,
  `IsApproximateSubgroup.smul_subgroup_inter_eq_empty_or_subset`.
* `Group.noncommProgression`,
  `Group.orderedBox`, `Group.evalOrderedBox`, `Group.mapsTo_evalOrderedBox`, `Group.Nilprogression`,
  `Group.Nilprogression.IsStepNilprogression`, `Group.Nilprogression.IsUpperTriangular`,
  `Group.Nilprogression.IsInNormalForm`, `Group.CosetNilprogression`,
  `Group.CosetNilprogression.quotientProgression`, `Group.CosetNilprogression.carrier`,
  `Group.CosetNilprogression.image_preimage_quotientProgression_eq_carrier`,
  `Group.CosetNilprogression.IsInNormalForm`, `Group.IsCosetNilprogressionInNormalForm`.
-/

@[expose] public section

open Set
open scoped Pointwise commutatorElement
/-! ### 1-Indexed Lower Central Series, Step Nilpotency, and Virtual Nilpotency -/

namespace Group
section LowerCentralSeriesOne

/-- The $1$-indexed lower central series $\gamma_n(G)$ of a group `G`, setting $\gamma_0(G) = \top$
and $\gamma_{n+1}(G) = (\top : \mathrm{Subgroup}\ G).\mathrm{lowerCentralSeries}\ n$. -/
def lowerCentralSeriesOne (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | n + 1 => (⊤ : Subgroup G).lowerCentralSeries n

/-- Definitional unfolding of `Group.lowerCentralSeriesOne`. -/
theorem lowerCentralSeriesOne_def (G : Type*) [Group G] (n : ℕ) :
    lowerCentralSeriesOne G n =
      match n with | 0 => ⊤ | m + 1 => (⊤ : Subgroup G).lowerCentralSeries m := by cases n <;> rfl

/-- The $0$-th term of `Group.lowerCentralSeriesOne` is `⊤`. -/
@[simp, grind =] theorem lowerCentralSeriesOne_zero (G : Type*) [Group G] :
    lowerCentralSeriesOne G 0 = ⊤ := rfl

/-- The $(n + 1)$-th term of `Group.lowerCentralSeriesOne` agrees with Mathlib's $0$-indexed
`Subgroup.lowerCentralSeries` at `n`. -/
@[simp, grind =] theorem lowerCentralSeriesOne_succ (G : Type*) [Group G] (n : ℕ) :
    lowerCentralSeriesOne G (n + 1) = (⊤ : Subgroup G).lowerCentralSeries n := rfl

/-- The first term of `Group.lowerCentralSeriesOne` is `⊤`. -/
@[simp] theorem lowerCentralSeriesOne_one (G : Type*) [Group G] :
    lowerCentralSeriesOne G 1 = ⊤ := rfl

/-- Every element of `G` belongs to $\gamma_1(G) = \top$. -/
theorem mem_lowerCentralSeriesOne_one {G : Type*} [Group G] (g : G) :
    g ∈ lowerCentralSeriesOne G 1 := Subgroup.mem_top g

/-- For $n \ge 1$, $\gamma_{n+1}(G) = [\gamma_n(G), \top]$. -/
theorem lowerCentralSeriesOne_succ_eq_commutator (G : Type*) [Group G] {n : ℕ} (hn : 1 ≤ n) :
    lowerCentralSeriesOne G (n + 1) = ⁅lowerCentralSeriesOne G n, ⊤⁆ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Every term of `Group.lowerCentralSeriesOne` is normal in `G`. -/
instance instNormalLowerCentralSeriesOne (G : Type*) [Group G] (n : ℕ) :
    (lowerCentralSeriesOne G n).Normal := by
  cases n with
  | zero => rw [lowerCentralSeriesOne_zero]; infer_instance
  | succ n => exact Subgroup.lowerCentralSeries_normal ⊤ n

/-- The second term $\gamma_2(G)$ equals the commutator subgroup `_root_.commutator G`. -/
theorem lowerCentralSeriesOne_two_eq_commutator (G : Type*) [Group G] :
    lowerCentralSeriesOne G 2 = _root_.commutator G := rfl

/-- Antitonicity of `Group.lowerCentralSeriesOne`. -/
theorem lowerCentralSeriesOne_antitone (G : Type*) [Group G] :
    Antitone (lowerCentralSeriesOne G) := by
  intro m n hmn
  cases m with
  | zero => rw [lowerCentralSeriesOne_zero]; exact le_top
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      simpa only [lowerCentralSeriesOne_succ] using
        (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.succ_le_succ_iff.mp hmn)

/-- Three-subgroups commutator filtration $[\gamma_i(G), \gamma_j(G)] \le \gamma_{i + j}(G)$. -/
theorem commutator_lowerCentralSeriesOne_le (G : Type*) [Group G] (i j : ℕ) :
    ⁅lowerCentralSeriesOne G i, lowerCentralSeriesOne G j⁆ ≤ lowerCentralSeriesOne G (i + j) := by
  cases i with
  | zero =>
    cases j with
    | zero => exact le_top
    | succ b =>
      rw [Nat.zero_add, lowerCentralSeriesOne_zero, lowerCentralSeriesOne_succ,
        Subgroup.commutator_comm, ← Subgroup.lowerCentralSeries_succ]
      exact (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ b)
  | succ a =>
    cases j with
    | zero =>
      rw [Nat.add_zero, lowerCentralSeriesOne_zero, lowerCentralSeriesOne_succ,
        ← Subgroup.lowerCentralSeries_succ]
      exact (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ a)
    | succ b =>
      rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega]
      exact Subgroup.commutator_lowerCentralSeries_le ⊤ a b

/-- Every group homomorphism $f : G \to^* H$ maps $\gamma_n(G)$ into $\gamma_n(H)$. -/
theorem map_lowerCentralSeriesOne_le {G H : Type*} [Group G] [Group H] (f : G →* H) (n : ℕ) :
    (lowerCentralSeriesOne G n).map f ≤ lowerCentralSeriesOne H n := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [lowerCentralSeriesOne_succ, Subgroup.map_lowerCentralSeries]
    exact Subgroup.lowerCentralSeries_mono n le_top

/-- Every surjective group homomorphism $f : G \to^* H$ maps $\gamma_n(G)$ onto $\gamma_n(H)$. -/
theorem map_lowerCentralSeriesOne_eq_of_surjective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) (n : ℕ) :
    (lowerCentralSeriesOne G n).map f = lowerCentralSeriesOne H n := by
  cases n <;> simp [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective f hf]

/-- A group `G` is nilpotent of step at most $s \in \mathbb{N}$ if $\gamma_{s+1}(G) = \bot$. -/
def IsNilpotentOfStep (G : Type*) [Group G] (s : ℕ) : Prop := lowerCentralSeriesOne G (s + 1) = ⊥

/-- Unfolding characterization of `Group.IsNilpotentOfStep`. -/
@[simp, grind =] theorem isNilpotentOfStep_iff {G : Type*} [Group G] {s : ℕ} :
    IsNilpotentOfStep G s ↔ lowerCentralSeriesOne G (s + 1) = ⊥ := Iff.rfl

/-- Bridge between `Group.IsNilpotentOfStep` and `Subgroup.lowerCentralSeries`. -/
theorem isNilpotentOfStep_iff_lowerCentralSeries_eq_bot (G : Type*) [Group G] (s : ℕ) :
    IsNilpotentOfStep G s ↔ (⊤ : Subgroup G).lowerCentralSeries s = ⊥ := Iff.rfl

/-- Monotonicity of `Group.IsNilpotentOfStep` in the step bound $s \le t$. -/
theorem IsNilpotentOfStep.mono {G : Type*} [Group G] {s t : ℕ} (hst : s ≤ t)
    (h : IsNilpotentOfStep G s) : IsNilpotentOfStep G t :=
  eq_bot_iff.mpr ((lowerCentralSeriesOne_antitone G (Nat.add_le_add_right hst 1)).trans h.le)

/-- Surjective homomorphic images preserve `Group.IsNilpotentOfStep`. -/
theorem IsNilpotentOfStep.of_surjective {G Q : Type*} [Group G] [Group Q] {s : ℕ}
    (h : IsNilpotentOfStep G s) {f : G →* Q} (hf : Function.Surjective f) :
    IsNilpotentOfStep Q s := by
  rw [isNilpotentOfStep_iff, ← map_lowerCentralSeriesOne_eq_of_surjective hf (s + 1),
    isNilpotentOfStep_iff.mp h, Subgroup.map_bot]

/-- Invariance of `Group.IsNilpotentOfStep` under group isomorphism. -/
theorem isNilpotentOfStep_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) {s : ℕ} :
    IsNilpotentOfStep G s ↔ IsNilpotentOfStep H s :=
  ⟨fun h ↦ h.of_surjective (f := e.toMonoidHom) e.surjective,
    fun h ↦ h.of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

/-- Subgroups of a step-$s$ nilpotent group are step-$s$ nilpotent. -/
theorem IsNilpotentOfStep.subgroup {G : Type*} [Group G] {s : ℕ} (h : IsNilpotentOfStep G s)
    (H : Subgroup G) : IsNilpotentOfStep H s := by
  rw [isNilpotentOfStep_iff_lowerCentralSeries_eq_bot, ← Subgroup.map_subtype_inj,
    Subgroup.map_bot, Subgroup.top_subtype_lowerCentralSeries, eq_bot_iff]
  exact (Subgroup.lowerCentralSeries_mono s le_top).trans
    ((isNilpotentOfStep_iff_lowerCentralSeries_eq_bot G s).mp h).le

/-- Every commutative group is nilpotent of step at most $1$. -/
theorem isNilpotentOfStep_one_of_commGroup (G : Type*) [CommGroup G] : IsNilpotentOfStep G 1 := by
  rw [isNilpotentOfStep_iff, lowerCentralSeriesOne_two_eq_commutator, eq_bot_iff,
    commutator_def, Subgroup.commutator_le]
  rintro x - y -; rw [Subgroup.mem_bot, commutatorElement_def, mul_comm x y]; group

/-- Every group satisfying `Group.IsNilpotentOfStep` is nilpotent (`Group.IsNilpotent`). -/
theorem IsNilpotentOfStep.isNilpotent {G : Type*} [Group G] {s : ℕ} (h : IsNilpotentOfStep G s) :
    IsNilpotent G :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr
    ⟨s, (isNilpotentOfStep_iff_lowerCentralSeries_eq_bot G s).mp h⟩

/-- If `G` is nilpotent of step at most $s$, then `Group.nilpotencyClass G ≤ s`. -/
theorem IsNilpotentOfStep.nilpotencyClass_le {G : Type*} [Group G] {s : ℕ}
    (h : IsNilpotentOfStep G s) : Group.nilpotencyClass G ≤ s := by
  have : IsNilpotent G := h.isNilpotent
  exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
    ((isNilpotentOfStep_iff_lowerCentralSeries_eq_bot G s).mp h)

/-- A group `G` is nilpotent iff it is nilpotent of step at most $s$ for some $s \in \mathbb{N}$. -/
theorem isNilpotent_iff_exists_isNilpotentOfStep (G : Type*) [Group G] :
    IsNilpotent G ↔ ∃ s : ℕ, IsNilpotentOfStep G s := Subgroup.nilpotent_iff_lowerCentralSeries

/-- `Group.IsVirtuallyNilpotent G` holds iff `G` has a finite-index step-$s$ nilpotent subgroup. -/
theorem isVirtuallyNilpotent_iff_exists_isNilpotentOfStep (G : Type*) [Group G] :
    IsVirtuallyNilpotent G ↔ ∃ (Γ : Subgroup G) (s : ℕ), Γ.FiniteIndex ∧ IsNilpotentOfStep Γ s :=
  ⟨fun ⟨Γ, hnil, hfin⟩ ↦
    let ⟨s, hs⟩ := (isNilpotent_iff_exists_isNilpotentOfStep Γ).mp hnil; ⟨Γ, s, hfin, hs⟩,
   fun ⟨Γ, _, hfin, hs⟩ ↦ ⟨Γ, hs.isNilpotent, hfin⟩⟩

/-- Non-abelian step-$2$ witness: `TauCeti.HeisenbergGroup R` is step-$2$ nilpotent. -/
theorem isNilpotentOfStep_two_heisenbergGroup (R : Type*) [Ring R] :
    IsNilpotentOfStep (TauCeti.HeisenbergGroup R) 2 := by
  rw [isNilpotentOfStep_iff_lowerCentralSeries_eq_bot]
  refine Subgroup.lowerCentralSeries_succ_eq_bot ⊤ ?_
  rw [Subgroup.top_lowerCentralSeries_one, TauCeti.HeisenbergGroup.commutator_eq_zAxis]
  exact TauCeti.HeisenbergGroup.zAxis_le_center

/-- Step-$1$ negative witness: `TauCeti.HeisenbergGroup ℤ` is not nilpotent of step at most $1$. -/
theorem not_isNilpotentOfStep_one_heisenbergGroup_int :
    ¬ IsNilpotentOfStep (TauCeti.HeisenbergGroup ℤ) 1 := by
  rw [isNilpotentOfStep_iff, lowerCentralSeriesOne_two_eq_commutator,
    TauCeti.HeisenbergGroup.commutator_eq_zAxis]
  intro hbot
  have hmem : (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup ℤ) ∈ (⊥ : Subgroup _) :=
    hbot ▸ TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩
  have hz : (1 : ℤ) = 0 := congrArg TauCeti.HeisenbergGroup.z (Subgroup.mem_bot.mp hmem)
  omega

/-- Finite non-nilpotent virtually nilpotent witness: $\mathrm{Perm}(\mathrm{Fin}\ 3)$. -/
theorem isVirtuallyNilpotent_perm_fin_three : IsVirtuallyNilpotent (Equiv.Perm (Fin 3)) :=
  ⟨⊥, inferInstance, inferInstance⟩

/-- Non-amenable negative witness: `FreeGroup (Fin 2)` is not virtually nilpotent. -/
theorem not_isVirtuallyNilpotent_freeGroup_fin_two :
    ¬ IsVirtuallyNilpotent (FreeGroup (Fin 2)) :=
  fun h ↦ not_isVirtuallySolvable_freeGroup_two (IsVirtuallySolvable.of_isVirtuallyNilpotent h)

end LowerCentralSeriesOne
end Group
/-! ### Approximate Subgroups and Subgroup/Coset Intersections -/

section ApproximateSubgroups
variable {G : Type*} [Group G]

/-- Characterization of `IsApproximateSubgroup` via a `Finset` left-covering
$A \cdot A \subseteq X \cdot A$ of cardinality $|X| \le K$. -/
theorem isApproximateSubgroup_iff_exists_finset {K : ℝ} {A : Set G} :
    IsApproximateSubgroup K A ↔
      (1 : G) ∈ A ∧ A⁻¹ = A ∧ ∃ X : Finset G, (X.card : ℝ) ≤ K ∧ A * A ⊆ (X : Set G) * A :=
  ⟨fun ⟨h1, hinv, ⟨X, hXcard, hXcov⟩⟩ ↦
    ⟨h1, hinv, X, hXcard, by simpa only [sq, smul_eq_mul] using hXcov⟩,
   fun ⟨h1, hinv, X, hXcard, hXcov⟩ ↦
    ⟨h1, hinv, X, hXcard, by simpa only [sq, smul_eq_mul] using hXcov⟩⟩

/-- Set-level characterization of `IsApproximateSubgroup`: $A$ is nonempty, $1 \in A$, $A^{-1} = A$,
and there exists a finite subset $X \subseteq G$ with $|X| \le K$ and $A \cdot A \subseteq X A$. -/
theorem isApproximateSubgroup_iff_exists_finite {K : ℝ} {A : Set G} :
    IsApproximateSubgroup K A ↔
      A.Nonempty ∧ (1 : G) ∈ A ∧ A⁻¹ = A ∧
        ∃ X : Set G, X.Finite ∧ (X.ncard : ℝ) ≤ K ∧ A * A ⊆ X * A := by
  rw [isApproximateSubgroup_iff_exists_finset]
  refine ⟨fun ⟨h1, hinv, X, hXcard, hXcov⟩ ↦
    ⟨⟨1, h1⟩, h1, hinv, (X : Set G), X.finite_toSet,
      by simpa only [Set.ncard_coe_finset] using hXcard, hXcov⟩, ?_⟩
  rintro ⟨-, h1, hinv, X, hXfin, hXcard, hXcov⟩
  refine ⟨h1, hinv, hXfin.toFinset, ?_, by simpa only [Finite.coe_toFinset] using hXcov⟩
  rwa [← Set.ncard_coe_finset, hXfin.coe_toFinset]

/-- Iterated product inclusion: if $A \cdot A \subseteq X \cdot A$, then
$A^m \subseteq X^{m-1} \cdot A$ for every $m \ge 1$. -/
theorem pow_subset_pow_mul_of_mul_self_subset {A X : Set G} (hAX : A * A ⊆ X * A) {m : ℕ}
    (hm : 1 ≤ m) : A ^ m ⊆ X ^ (m - 1) * A :=
  Set.pow_subset_pow_mul_of_sq_subset_mul (by simpa only [sq] using hAX)
    (Nat.one_le_iff_ne_zero.mp hm)

/-- Iterated product cardinality bound $|A^m| \le K^{m-1} |A|$ for finite $K$-approximate
subgroups. -/
theorem IsApproximateSubgroup.ncard_pow_le {K : ℝ} {A : Set G} (hA : IsApproximateSubgroup K A)
    (hfin : A.Finite) (m : ℕ) : ((A ^ m).ncard : ℝ) ≤ K ^ (m - 1) * (A.ncard : ℝ) := by
  classical
  let F : Finset G := hfin.toFinset
  have hF : (F : Set G) = A := hfin.coe_toFinset
  have hAF : IsApproximateSubgroup K (F : Set G) := hF.symm ▸ hA
  have hpow : (A ^ m).ncard = (F ^ m).card := by
    rw [← hF, ← Finset.coe_pow, Set.ncard_coe_finset]
  have hAcard : A.ncard = F.card := by rw [← hF, Set.ncard_coe_finset]
  simpa only [hpow, hAcard] using hAF.card_pow_le (n := m)

private lemma inv_mul_mem_sq_of_inv_eq_self {A : Set G} (hinv : A⁻¹ = A) (z : G) {a₀ a₁ : G}
    (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A) : (z * a₀)⁻¹ * (z * a₁) ∈ A ^ 2 := by
  have heq : (z * a₀)⁻¹ * (z * a₁) = a₀⁻¹ * a₁ := by group
  rw [heq, sq]; exact ⟨a₀⁻¹, hinv ▸ Set.inv_mem_inv.mpr ha₀, a₁, ha₁, rfl⟩

/-- Tao's subgroup intersection lemma (intrinsic form in $H$): if $A \subseteq G$ is a
$K$-approximate subgroup and $H \le G$ is a subgroup, then $A^2 \cap H$ pulled back to $H$ is a
$K^3$-approximate subgroup of $H$. -/
theorem IsApproximateSubgroup.preimage_subtype_sq {K : ℝ} {A : Set G}
    (hA : IsApproximateSubgroup K A) (H : Subgroup G) :
    IsApproximateSubgroup (K ^ 3) ((Subtype.val : H → G) ⁻¹' (A ^ 2)) where
  one_mem := by
    simp only [Set.mem_preimage, Subgroup.coe_one, sq]
    exact ⟨1, hA.one_mem, 1, hA.one_mem, mul_one 1⟩
  inv_eq_self := by
    ext x; simp only [Set.mem_inv, Set.mem_preimage, Subgroup.coe_inv]
    rw [← Set.mem_inv, ← inv_pow, hA.inv_eq_self]
  sq_covBySMul := by
    classical
    obtain ⟨X, hXcard, hXcov⟩ := hA.sq_covBySMul
    have hXmul : A ^ 2 ⊆ (X : Set G) * A := by simpa only [smul_eq_mul] using hXcov
    have hA4 : A ^ 4 ⊆ ((X ^ 3 : Finset G) : Set G) * A :=
      (Finset.coe_pow X 3).symm ▸ Set.pow_subset_pow_mul_of_sq_subset_mul hXmul (by decide)
    let P : ↥(X ^ 3) → Prop := fun z ↦ ∃ (h : H) (a : G), a ∈ A ∧ (z : G) * a = (h : G)
    let Z : Finset ↥(X ^ 3) := Finset.univ.filter P
    let pick : ↥(X ^ 3) → H := fun z ↦ if hz : P z then hz.choose else 1
    refine ⟨Z.image pick, ?_, ?_⟩
    · calc
        ((Z.image pick).card : ℝ) ≤ (Fintype.card ↥(X ^ 3) : ℝ) := by
          exact_mod_cast Finset.card_image_le.trans (Finset.card_le_univ Z)
        _ = ((X ^ 3).card : ℝ) := by simp
        _ ≤ (X.card : ℝ) ^ 3 := by exact_mod_cast Finset.card_pow_le
        _ ≤ K ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hXcard 3
    · intro x hx; rw [sq] at hx; rcases hx with ⟨u, hu, v, hv, rfl⟩
      have hA4_mem : ((u * v : H) : G) ∈ A ^ 4 := by
        rw [Subgroup.coe_mul, show (4 : ℕ) = 2 + 2 from rfl, pow_add]; exact ⟨u, hu, v, hv, rfl⟩
      rcases hA4 hA4_mem with ⟨z, hzX, a₁, ha₁, hza₁⟩
      have hzP : P ⟨z, hzX⟩ := ⟨u * v, a₁, ha₁, hza₁⟩
      let z₀ : ↥(X ^ 3) := ⟨z, hzX⟩
      rcases (show ∃ a₀ ∈ A, z * a₀ = (pick z₀ : G) by
        simp only [pick, z₀, hzP, ↓reduceDIte]; exact hzP.choose_spec) with ⟨a₀, ha₀, hza₀⟩
      have hdiff : (((pick z₀)⁻¹ * (u * v) : H) : G) ∈ A ^ 2 := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, ← hza₀, ← hza₁]
        exact inv_mul_mem_sq_of_inv_eq_self hA.inv_eq_self z ha₀ ha₁
      rw [smul_eq_mul]
      exact ⟨pick z₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem pick
        (Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hzP⟩)),
        (pick z₀)⁻¹ * (u * v), hdiff, mul_inv_cancel_left (pick z₀) (u * v)⟩

/-- Tao's subgroup intersection lemma (ambient form in $G$): $A^2 \cap H$ is a $K^3$-approximate
subgroup of $G$. -/
theorem IsApproximateSubgroup.sq_inter_subgroup {K : ℝ} {A : Set G}
    (hA : IsApproximateSubgroup K A) (H : Subgroup G) :
    IsApproximateSubgroup (K ^ 3) (A ^ 2 ∩ (H : Set G)) := by
  have himg := (hA.preimage_subtype_sq H).image H.subtype
  have heq : (H.subtype : H → G) '' ((Subtype.val : H → G) ⁻¹' (A ^ 2)) = A ^ 2 ∩ (H : Set G) := by
    rw [Subgroup.coe_subtype, Set.image_preimage_eq_inter_range, Subtype.range_coe]
  rwa [heq] at himg

/-- Left-coset dichotomy for $K$-approximate subgroups: $(z H) \cap A = \emptyset$ or
$(z H) \cap A \subseteq g \cdot (A^2 \cap H)$ for some $g \in (z H) \cap A$. -/
theorem IsApproximateSubgroup.smul_subgroup_inter_eq_empty_or_subset {K : ℝ} {A : Set G}
    (hA : IsApproximateSubgroup K A) (H : Subgroup G) (z : G) :
    (z • (H : Set G)) ∩ A = ∅ ∨
      ∃ g ∈ (z • (H : Set G)) ∩ A, (z • (H : Set G)) ∩ A ⊆ g • (A ^ 2 ∩ (H : Set G)) := by
  rcases Set.eq_empty_or_nonempty ((z • (H : Set G)) ∩ A) with hemp | ⟨g, hg⟩
  · exact Or.inl hemp
  · refine Or.inr ⟨g, hg, fun a ha ↦ ?_⟩
    rcases hg.1 with ⟨h₀, hh₀, rfl⟩; rcases ha.1 with ⟨h₁, hh₁, rfl⟩
    have hmemA2 : (z • h₀)⁻¹ * (z • h₁) ∈ A ^ 2 := by
      simpa only [one_mul] using inv_mul_mem_sq_of_inv_eq_self hA.inv_eq_self (1 : G) hg.2 ha.2
    have hmemH : (z • h₀)⁻¹ * (z • h₁) ∈ (H : Set G) := by
      have hgrp : (z • h₀)⁻¹ * (z • h₁) = h₀⁻¹ * h₁ := by simp only [smul_eq_mul]; group
      rw [hgrp]; exact H.mul_mem (H.inv_mem hh₀) hh₁
    exact ⟨(z • h₀)⁻¹ * (z • h₁), ⟨hmemA2, hmemH⟩, mul_inv_cancel_left (z • h₀) (z • h₁)⟩

end ApproximateSubgroups
/-! ### Normalizer Quotients, Noncommutative Progressions, and Coset Nilprogressions -/

namespace Group
section SignedWords

/-- Signed power $g^{\pm 1}$ of an element $g \in G$ indexed by `b : Bool`. -/
def signedGen {G : Type*} [Inv G] (g : G) (b : Bool) : G := if b then g else g⁻¹

/-- Definitional unfolding of `Group.signedGen`. -/
theorem signedGen_def {G : Type*} [Inv G] (g : G) (b : Bool) :
    signedGen g b = if b then g else g⁻¹ := rfl

/-- Evaluating `Group.signedGen` at `true` returns `g`. -/
@[simp, grind =] theorem signedGen_true {G : Type*} [Inv G] (g : G) : signedGen g true = g := rfl

/-- Evaluating `Group.signedGen` at `false` returns `g⁻¹`. -/
@[simp, grind =] theorem signedGen_false {G : Type*} [Inv G] (g : G) :
    signedGen g false = g⁻¹ := rfl

/-- Negating the sign bit inverts `Group.signedGen`. -/
@[simp, grind =] theorem signedGen_not {G : Type*} [InvolutiveInv G] (g : G) (b : Bool) :
    signedGen g (!b) = (signedGen g b)⁻¹ := by cases b <;> simp

/-- Group homomorphisms commute with `Group.signedGen`. -/
@[simp, grind =] theorem map_signedGen {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (g : G)
    (b : Bool) : f (signedGen g b) = signedGen (f g) b := by cases b <;> simp
section GroupWords
variable {G : Type*} [Group G]

/-- Evaluation of a formal signed generator word `w : List (Fin r × Bool)` on `u : Fin r → G`. -/
def evalSignedWord {r : ℕ} (u : Fin r → G) (w : List (Fin r × Bool)) : G :=
  (w.map fun p ↦ signedGen (u p.1) p.2).prod

/-- Definitional unfolding of `Group.evalSignedWord`. -/
theorem evalSignedWord_def {r : ℕ} (u : Fin r → G) (w : List (Fin r × Bool)) :
    evalSignedWord u w = (w.map fun p ↦ signedGen (u p.1) p.2).prod := rfl

/-- The empty signed word evaluates to `1`. -/
@[simp, grind =] theorem evalSignedWord_nil {r : ℕ} (u : Fin r → G) : evalSignedWord u [] = 1 := rfl

/-- Evaluation of `Group.evalSignedWord` on a cons word. -/
@[simp, grind =] theorem evalSignedWord_cons {r : ℕ} (u : Fin r → G) (p : Fin r × Bool)
    (w : List (Fin r × Bool)) :
    evalSignedWord u (p :: w) = signedGen (u p.1) p.2 * evalSignedWord u w := rfl

/-- Evaluation of `Group.evalSignedWord` on concatenated words. -/
@[simp, grind =] theorem evalSignedWord_append {r : ℕ} (u : Fin r → G)
    (w₁ w₂ : List (Fin r × Bool)) :
    evalSignedWord u (w₁ ++ w₂) = evalSignedWord u w₁ * evalSignedWord u w₂ := by
  simp [evalSignedWord]

/-- The noncommutative progression $P(u_1, \dots, u_r; N_1, \dots, N_r) \subseteq G$ of formal word
products in $\{u_1^{\pm 1}, \dots, u_r^{\pm 1}\}$ using each letter index $i$ at most
$\lfloor N_i \rfloor$ times. -/
def noncommProgression {r : ℕ} (u : Fin r → G) (N : Fin r → ℝ) : Set G :=
  evalSignedWord u ''
    {w : List (Fin r × Bool) | ∀ i : Fin r, ((w.countP fun p ↦ p.1 == i) : ℤ) ≤ ⌊N i⌋}

/-- Definitional unfolding of `Group.noncommProgression`. -/
theorem noncommProgression_def {r : ℕ} (u : Fin r → G) (N : Fin r → ℝ) :
    noncommProgression u N = evalSignedWord u ''
      {w : List (Fin r × Bool) | ∀ i : Fin r, ((w.countP fun p ↦ p.1 == i) : ℤ) ≤ ⌊N i⌋} := rfl

/-- Membership characterization for `Group.noncommProgression`. -/
@[simp, grind =] theorem mem_noncommProgression_iff {r : ℕ} {u : Fin r → G} {N : Fin r → ℝ}
    {g : G} : g ∈ noncommProgression u N ↔ ∃ w : List (Fin r × Bool),
      (∀ i : Fin r, ((w.countP fun p ↦ p.1 == i) : ℤ) ≤ ⌊N i⌋) ∧ evalSignedWord u w = g := Iff.rfl

/-- A rank-$0$ noncommutative progression equals $\{1\}$. -/
@[simp, grind =] theorem noncommProgression_zero (u : Fin 0 → G) (N : Fin 0 → ℝ) :
    noncommProgression u N = {1} := by
  ext g; simp only [mem_noncommProgression_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hg ↦ ⟨[], fun i ↦ Fin.elim0 i, hg.symm⟩⟩
  rintro ⟨w, -, rfl⟩; cases w with | nil => rfl | cons hd _ => exact Fin.elim0 hd.1

/-- For nonnegative scales $N_i \ge 0$, $1 \in P(u; N)$. -/
theorem one_mem_noncommProgression {r : ℕ} (u : Fin r → G) {N : Fin r → ℝ}
    (hN : ∀ i : Fin r, 0 ≤ N i) : (1 : G) ∈ noncommProgression u N :=
  ⟨[], fun i ↦ by
    simpa only [List.countP_nil, CharP.cast_eq_zero] using Int.floor_nonneg.mpr (hN i), rfl⟩

/-- When $N_i \ge 1$ for all $i$, each generator $u_i$ belongs to $P(u; N)$. -/
theorem gen_mem_noncommProgression {r : ℕ} {u : Fin r → G} {N : Fin r → ℝ}
    (hN : ∀ i : Fin r, 1 ≤ N i) (i : Fin r) : u i ∈ noncommProgression u N := by
  refine ⟨[(i, true)], fun j ↦ ?_, mul_one (u i)⟩
  simp only [List.countP_cons, List.countP_nil, Nat.zero_add]
  by_cases hij : i = j
  · subst hij; simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_one]
    exact Int.le_floor.mpr (by simpa only [Int.cast_one] using hN i)
  · simp only [beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte, CharP.cast_eq_zero]
    exact Int.floor_nonneg.mpr (zero_le_one.trans (hN j))

/-- A noncommutative progression $P(u; N)$ lies in any subgroup containing all generators $u_i$. -/
theorem noncommProgression_subset_subgroup {r : ℕ} {u : Fin r → G} (N : Fin r → ℝ) {K : Subgroup G}
    (hu : ∀ i : Fin r, u i ∈ K) : noncommProgression u N ⊆ (K : Set G) := by
  rintro _ ⟨w, -, rfl⟩; induction w with
  | nil => exact K.one_mem
  | cons hd tl ih =>
    rw [evalSignedWord_cons]
    exact K.mul_mem (by cases hd.2; exacts [K.inv_mem (hu hd.1), hu hd.1]) ih

/-- Every noncommutative progression $P(u; N)$ is symmetric ($P(u; N)^{-1} = P(u; N)$). -/
@[simp, grind =] theorem inv_noncommProgression {r : ℕ} (u : Fin r → G) (N : Fin r → ℝ) :
    (noncommProgression u N)⁻¹ = noncommProgression u N := by
  have hprod : ∀ v : List (Fin r × Bool),
      evalSignedWord u (v.reverse.map fun p ↦ (p.1, !p.2)) = (evalSignedWord u v)⁻¹ := fun v ↦ by
    induction v with
    | nil => simp
    | cons hd tl ih => rw [List.reverse_cons, List.map_append, evalSignedWord_append, ih]; simp
  have hsub : (noncommProgression u N)⁻¹ ⊆ noncommProgression u N := by
    rintro x ⟨w, hw, heq⟩
    refine ⟨w.reverse.map fun p ↦ (p.1, !p.2), fun i ↦ ?_, by rw [hprod w, heq, inv_inv]⟩
    have hcnt : ((w.reverse.map fun p ↦ (p.1, !p.2)).countP fun p ↦ p.1 == i) =
        (w.countP fun p ↦ p.1 == i) := by simp only [List.countP_map, List.countP_reverse]; rfl
    exact hcnt ▸ hw i
  exact Set.Subset.antisymm hsub fun x hx ↦
    Set.mem_inv.mpr (inv_inv x ▸ Set.inv_mem_inv.mpr (hsub (Set.inv_mem_inv.mpr hx)))

/-- Every noncommutative progression $P(u; N)$ is finite. -/
theorem finite_noncommProgression {r : ℕ} (u : Fin r → G) (N : Fin r → ℝ) :
    (noncommProgression u N).Finite := by
  have hfin_len : ∀ k : ℕ, {w : List (Fin r × Bool) | w.length ≤ k}.Finite := fun k ↦ by
    induction k with
    | zero =>
      have heq : {w : List (Fin r × Bool) | w.length ≤ 0} = {[]} := by ext w; simp
      exact heq ▸ Set.finite_singleton []
    | succ k ih =>
      have hsub : {w : List (Fin r × Bool) | w.length ≤ k + 1} ⊆ {[]} ∪
          (fun p : (Fin r × Bool) × List (Fin r × Bool) ↦ p.1 :: p.2) ''
            (Set.univ ×ˢ {w : List (Fin r × Bool) | w.length ≤ k}) := by
        rintro (_ | ⟨a, tl⟩) hw
        · exact Or.inl (Set.mem_singleton [])
        · exact Or.inr ⟨(a, tl), ⟨trivial, Nat.le_of_succ_le_succ hw⟩, rfl⟩
      exact ((Set.finite_singleton []).union ((Set.finite_univ.prod ih).image _)).subset hsub
  have hlen_sum : ∀ w : List (Fin r × Bool),
      w.length = ∑ i : Fin r, w.countP (fun p ↦ p.1 == i) := fun w ↦ by
    induction w with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.length_cons, List.countP_cons, ih, Finset.sum_add_distrib]
      have h1 : (∑ x : Fin r, if (hd.1 == x) = true then 1 else 0) = 1 := by simp
      omega
  refine ((hfin_len (∑ i : Fin r, (⌊N i⌋).natAbs)).subset fun w hw ↦ ?_).image (evalSignedWord u)
  rw [Set.mem_ofPred_eq, hlen_sum w]
  exact Finset.sum_le_sum fun i _ ↦ by have := hw i; omega
end GroupWords
/-- Homomorphism naturality of `Group.evalSignedWord`. -/
theorem map_evalSignedWord {G Q : Type*} [Group G] [Group Q] (f : G →* Q) {r : ℕ} (u : Fin r → G)
    (w : List (Fin r × Bool)) : f (evalSignedWord u w) = evalSignedWord (f ∘ u) w := by
  rw [evalSignedWord, evalSignedWord, map_list_prod, List.map_map]
  congr 2; ext p; exact map_signedGen f (u p.1) p.2

/-- Homomorphism functoriality $f(P(u; N)) = P(f \circ u; N)$ of noncommutative progressions. -/
theorem image_noncommProgression {G Q : Type*} [Group G] [Group Q] (f : G →* Q) {r : ℕ}
    (u : Fin r → G) (N : Fin r → ℝ) :
    f '' noncommProgression u N = noncommProgression (f ∘ u) N := by
  ext y; simp only [noncommProgression, Set.mem_image, exists_exists_and_eq_and, map_evalSignedWord]

/-- Index shift $(j + 1 + k)$ into `Fin r` for the tail generators $u_{j+1}, \dots, u_r$. -/
def tailIdx {r : ℕ} (j : Fin r) (k : Fin (r - (j.val + 1))) : Fin r := ⟨j.val + 1 + k.val, by omega⟩

/-- Definitional unfolding of `Group.tailIdx`. -/
theorem tailIdx_def {r : ℕ} (j : Fin r) (k : Fin (r - (j.val + 1))) :
    tailIdx j k = ⟨j.val + 1 + k.val, by omega⟩ := rfl

/-- Underlying natural-number value of `Group.tailIdx`. -/
@[simp, grind =] theorem val_tailIdx {r : ℕ} (j : Fin r) (k : Fin (r - (j.val + 1))) :
    (tailIdx j k).val = j.val + 1 + k.val := rfl

/-- Tail generator tuple $(u_{j+1}, \dots, u_r)$ for upper-triangular commutator relations. -/
def tailGen {G : Type*} {r : ℕ} (u : Fin r → G) (j : Fin r) : Fin (r - (j.val + 1)) → G :=
  fun k ↦ u (tailIdx j k)

/-- Definitional unfolding of `Group.tailGen`. -/
theorem tailGen_def {G : Type*} {r : ℕ} (u : Fin r → G) (j : Fin r) :
    tailGen u j = fun k ↦ u (tailIdx j k) := rfl

/-- Evaluation of `Group.tailGen` at a tail index `k`. -/
@[simp, grind =] theorem tailGen_apply {G : Type*} {r : ℕ} (u : Fin r → G) (j : Fin r)
    (k : Fin (r - (j.val + 1))) : tailGen u j k = u (tailIdx j k) := rfl

/-- Tail scale tuple $(C N_{j+1} / (N_i N_j), \dots, C N_r / (N_i N_j))$. -/
noncomputable def tailScale {r : ℕ} (N : Fin r → ℝ) (C : ℝ) (i j : Fin r) :
    Fin (r - (j.val + 1)) → ℝ := fun k ↦ C * N (tailIdx j k) / (N i * N j)

/-- Definitional unfolding of `Group.tailScale`. -/
theorem tailScale_def {r : ℕ} (N : Fin r → ℝ) (C : ℝ) (i j : Fin r) :
    tailScale N C i j = fun k ↦ C * N (tailIdx j k) / (N i * N j) := rfl

/-- Evaluation of `Group.tailScale` at a tail index `k`. -/
@[simp, grind =] theorem tailScale_apply {r : ℕ} (N : Fin r → ℝ) (C : ℝ) (i j : Fin r)
    (k : Fin (r - (j.val + 1))) : tailScale N C i j k = C * N (tailIdx j k) / (N i * N j) := rfl

/-- The integer coordinate box $\prod_{i=1}^r (\mathbb{Z} \cap [-N_i / C, N_i / C])$. -/
def orderedBox (r : ℕ) (N : Fin r → ℝ) (C : ℝ) : Set (Fin r → ℤ) :=
  {n : Fin r → ℤ | ∀ i : Fin r, -(N i / C) ≤ (n i : ℝ) ∧ (n i : ℝ) ≤ N i / C}

/-- Definitional unfolding of `Group.orderedBox`. -/
theorem orderedBox_def (r : ℕ) (N : Fin r → ℝ) (C : ℝ) :
    orderedBox r N C =
      {n : Fin r → ℤ | ∀ i : Fin r, -(N i / C) ≤ (n i : ℝ) ∧ (n i : ℝ) ≤ N i / C} := rfl

/-- Membership characterization for `Group.orderedBox`. -/
@[simp, grind =] theorem mem_orderedBox_iff {r : ℕ} {N : Fin r → ℝ} {C : ℝ} {n : Fin r → ℤ} :
    n ∈ orderedBox r N C ↔ ∀ i : Fin r, -(N i / C) ≤ (n i : ℝ) ∧ (n i : ℝ) ≤ N i / C := Iff.rfl

/-- Division-free characterization of `Group.orderedBox` when $C > 0$. -/
theorem mem_orderedBox_iff_mul_le {r : ℕ} {N : Fin r → ℝ} {C : ℝ} (hC : 0 < C) {n : Fin r → ℤ} :
    n ∈ orderedBox r N C ↔ ∀ i : Fin r, -N i ≤ C * (n i : ℝ) ∧ C * (n i : ℝ) ≤ N i := by
  rw [mem_orderedBox_iff]
  exact forall_congr' fun i ↦ by
    rw [← neg_div, div_le_iff₀ hC, le_div_iff₀ hC, mul_comm (n i : ℝ) C]

/-- Signed word representing $u_i^m$ via $|m|$ copies of $u_i^{\mathrm{sgn}(m)}$. -/
def zpowSignedWord {r : ℕ} (i : Fin r) (m : ℤ) : List (Fin r × Bool) :=
  List.replicate m.natAbs (i, decide (0 ≤ m))

/-- Definitional unfolding of `Group.zpowSignedWord`. -/
theorem zpowSignedWord_def {r : ℕ} (i : Fin r) (m : ℤ) :
    zpowSignedWord i m = List.replicate m.natAbs (i, decide (0 ≤ m)) := rfl

/-- The signed power word for exponent `0` is empty. -/
@[simp, grind =] theorem zpowSignedWord_zero {r : ℕ} (i : Fin r) : zpowSignedWord i 0 = [] := rfl

/-- The length of `Group.zpowSignedWord i m` equals `m.natAbs`. -/
@[simp, grind =] theorem length_zpowSignedWord {r : ℕ} (i : Fin r) (m : ℤ) :
    (zpowSignedWord i m).length = m.natAbs := by simp [zpowSignedWord]
section OrderedBoxEval
variable {G : Type*} [Group G]

/-- Ordered product map $(n_1, \dots, n_r) \mapsto u_1^{n_1} \cdots u_r^{n_r}$. -/
def evalOrderedBox {r : ℕ} (u : Fin r → G) (n : Fin r → ℤ) : G :=
  (List.ofFn fun i : Fin r ↦ u i ^ n i).prod

/-- Definitional unfolding of `Group.evalOrderedBox`. -/
theorem evalOrderedBox_def {r : ℕ} (u : Fin r → G) (n : Fin r → ℤ) :
    evalOrderedBox u n = (List.ofFn fun i : Fin r ↦ u i ^ n i).prod := rfl

/-- Evaluating `Group.evalOrderedBox` at the zero coordinate tuple returns `1`. -/
@[simp, grind =] theorem evalOrderedBox_zero {r : ℕ} (u : Fin r → G) :
    evalOrderedBox u 0 = 1 := by simp [evalOrderedBox]

/-- Evaluating `Group.evalOrderedBox` at rank `0` returns `1`. -/
@[simp, grind =] theorem evalOrderedBox_fin_zero (u : Fin 0 → G) (n : Fin 0 → ℤ) :
    evalOrderedBox u n = 1 := by simp [evalOrderedBox]

/-- Evaluating `Group.evalSignedWord` on `Group.zpowSignedWord i m` yields `u i ^ m`. -/
@[simp, grind =] theorem evalSignedWord_zpowSignedWord {r : ℕ} (u : Fin r → G) (i : Fin r)
    (m : ℤ) : evalSignedWord u (zpowSignedWord i m) = u i ^ m := by
  by_cases hm : 0 ≤ m
  · simp only [zpowSignedWord, hm, decide_true, evalSignedWord, List.map_replicate, signedGen_true,
      List.prod_replicate]
    rw [← zpow_natCast, Int.natAbs_of_nonneg hm]
  · simp only [zpowSignedWord, hm, decide_false, evalSignedWord, List.map_replicate,
      signedGen_false, List.prod_replicate, inv_pow]
    have hneg : m = -(m.natAbs : ℤ) := by omega
    conv_rhs => rw [hneg, zpow_neg, zpow_natCast]

/-- For $C \ge 1$ and $N_i \ge 0$, `evalOrderedBox u` maps `orderedBox r N C` into
`noncommProgression u N`. -/
theorem mapsTo_evalOrderedBox {r : ℕ} (u : Fin r → G) {N : Fin r → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (hN : ∀ i : Fin r, 0 ≤ N i) :
    Set.MapsTo (evalOrderedBox u) (orderedBox r N C) (noncommProgression u N) := by
  intro n hn
  let words : List (List (Fin r × Bool)) := List.ofFn fun j : Fin r ↦ zpowSignedWord j (n j)
  have heval : ∀ l : List (Fin r),
      evalSignedWord u ((l.map fun j ↦ zpowSignedWord j (n j)).flatten) =
        (l.map fun j ↦ u j ^ n j).prod := fun l ↦ by
    induction l with
    | nil => simp [evalSignedWord_nil]
    | cons hd tl ih =>
      simp [List.flatten_cons, evalSignedWord_append, evalSignedWord_zpowSignedWord, ih]
  have hcnt : ∀ (i : Fin r) (l : List (Fin r)), l.Nodup →
      (((l.map fun j ↦ zpowSignedWord j (n j)).flatten).countP fun p ↦ p.1 == i) =
        if i ∈ l then (n i).natAbs else 0 := fun i l hnd ↦ by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rcases List.nodup_cons.mp hnd with ⟨hnmem, hnd_tl⟩
      simp only [List.map_cons, List.flatten_cons, List.countP_append, ih hnd_tl, List.mem_cons]
      by_cases hihd : i = hd
      · subst hihd; simp [hnmem, zpowSignedWord, List.countP_replicate]
      · have hne : (hd == i) = false := beq_eq_false_iff_ne.mpr (Ne.symm hihd)
        simp [hihd, zpowSignedWord, List.countP_replicate, hne]
  refine ⟨words.flatten, fun i ↦ ?_, by simp [words, evalOrderedBox, List.ofFn_eq_map, heval]⟩
  have hfn : words = (List.finRange r).map fun j ↦ zpowSignedWord j (n j) := by
    simp [words, List.ofFn_eq_map]
  rw [hfn, hcnt i (List.finRange r) (List.nodup_finRange r),
    ite_eq_left_iff.mpr fun h ↦ (h (List.mem_finRange i)).elim]
  have hdiv : N i / C ≤ N i := div_le_self (hN i) hC
  by_cases hni : 0 ≤ n i
  · have hpos : ((n i).natAbs : ℤ) = n i := by omega
    rw [hpos, Int.le_floor]; exact (hn i).2.trans hdiv
  · have hneg : ((n i).natAbs : ℤ) = -n i := by omega
    rw [hneg, Int.le_floor, Int.cast_neg]; linarith [(hn i).1, hdiv]
end OrderedBoxEval
end SignedWords
/-- Bundled rank-$r$ noncommutative progression $P(u_1, \dots, u_r; N_1, \dots, N_r)$ in `G`. -/
@[ext]
structure Nilprogression (G : Type*) (r : ℕ) where
  /-- The $r$-tuple of generators $(u_1, \dots, u_r)$ in `G`. -/
  gen : Fin r → G
  /-- The $r$-tuple of real scales $(N_1, \dots, N_r)$. -/
  scale : Fin r → ℝ
namespace Nilprogression
/-- For positive rank $r \ge 1$, `Group.Nilprogression` has distinct scale tuples. -/
instance instNontrivial {G : Type*} [One G] {r : ℕ} [NeZero r] :
    Nontrivial (Nilprogression G r) :=
  ⟨⟨fun _ ↦ 1, fun _ ↦ 1⟩, ⟨fun _ ↦ 1, fun _ ↦ 2⟩, fun h ↦ by
    have h0 := congrFun (congrArg Nilprogression.scale h) ⟨0, NeZero.pos r⟩; norm_num at h0⟩
end Nilprogression
section NilprogressionAPI
variable {G : Type*} [Group G]

/-- Underlying subset $P(u_1, \dots, u_r; N_1, \dots, N_r) \subseteq G$ of `P₀`. -/
def Nilprogression.progression {r : ℕ} (P₀ : Nilprogression G r) : Set G :=
  noncommProgression P₀.gen P₀.scale

/-- Definitional unfolding of `Group.Nilprogression.progression`. -/
theorem Nilprogression.progression_def {r : ℕ} (P₀ : Nilprogression G r) :
    P₀.progression = noncommProgression P₀.gen P₀.scale := rfl

/-- Underlying progression of `Group.Nilprogression.mk u N`. -/
@[simp, grind =] theorem Nilprogression.progression_mk {r : ℕ} (u : Fin r → G) (N : Fin r → ℝ) :
    (Nilprogression.mk u N).progression = noncommProgression u N := rfl

/-- Every `Group.Nilprogression.progression` is symmetric. -/
@[simp, grind =] theorem Nilprogression.inv_progression {r : ℕ} (P₀ : Nilprogression G r) :
    P₀.progression⁻¹ = P₀.progression := inv_noncommProgression P₀.gen P₀.scale

/-- A rank-$0$ `Group.Nilprogression` has underlying progression `{1}`. -/
@[simp, grind =] theorem Nilprogression.progression_zero (P₀ : Nilprogression G 0) :
    P₀.progression = {1} := noncommProgression_zero P₀.gen P₀.scale

/-- The underlying subset `P₀.progression` of any `Group.Nilprogression` is finite. -/
theorem Nilprogression.finite_progression {r : ℕ} (P₀ : Nilprogression G r) :
    P₀.progression.Finite := finite_noncommProgression P₀.gen P₀.scale

/-- Subgroup $\langle u_1, \dots, u_r \rangle \le G$ generated by `P₀.gen`. -/
def Nilprogression.subgroup {r : ℕ} (P₀ : Nilprogression G r) : Subgroup G :=
  Subgroup.closure (Set.range P₀.gen)

/-- Definitional unfolding of `Group.Nilprogression.subgroup`. -/
theorem Nilprogression.subgroup_def {r : ℕ} (P₀ : Nilprogression G r) :
    P₀.subgroup = Subgroup.closure (Set.range P₀.gen) := rfl

/-- Generated subgroup of `Group.Nilprogression.mk u N`. -/
@[simp, grind =] theorem Nilprogression.subgroup_mk {r : ℕ} (u : Fin r → G) (N : Fin r → ℝ) :
    (Nilprogression.mk u N).subgroup = Subgroup.closure (Set.range u) := rfl

/-- A rank-$0$ `Group.Nilprogression` generates the trivial subgroup `⊥`. -/
@[simp, grind =] theorem Nilprogression.subgroup_zero (P₀ : Nilprogression G 0) :
    P₀.subgroup = ⊥ := by simp [subgroup]

/-- Each generator `P₀.gen i` belongs to `P₀.subgroup`. -/
@[simp] theorem Nilprogression.gen_mem_subgroup {r : ℕ} (P₀ : Nilprogression G r) (i : Fin r) :
    P₀.gen i ∈ P₀.subgroup := Subgroup.subset_closure (Set.mem_range_self i)

/-- `P₀` is a nilprogression of step at most $s$ if $N_i \ge 1$ and `P₀.subgroup` is step-$s$
nilpotent. -/
def Nilprogression.IsStepNilprogression {r : ℕ} (P₀ : Nilprogression G r) (s : ℕ) : Prop :=
  (∀ i : Fin r, 1 ≤ P₀.scale i) ∧ IsNilpotentOfStep P₀.subgroup s

/-- Unfolding characterization of `Group.Nilprogression.IsStepNilprogression`. -/
@[simp, grind =] theorem Nilprogression.isStepNilprogression_iff {r : ℕ} (P₀ : Nilprogression G r)
    (s : ℕ) : P₀.IsStepNilprogression s ↔
      (∀ i : Fin r, 1 ≤ P₀.scale i) ∧ IsNilpotentOfStep P₀.subgroup s := Iff.rfl

/-- Upper-triangular commutator condition for `Group.Nilprogression` at parameter $C$. -/
def Nilprogression.IsUpperTriangular {r : ℕ} (P₀ : Nilprogression G r) (C : ℝ) : Prop :=
  ∀ i j : Fin r, i < j → ∀ b₁ b₂ : Bool,
    ⁅signedGen (P₀.gen i) b₁, signedGen (P₀.gen j) b₂⁆ ∈
      noncommProgression (tailGen P₀.gen j) (tailScale P₀.scale C i j)

/-- Unfolding characterization of `Group.Nilprogression.IsUpperTriangular`. -/
@[simp, grind =] theorem Nilprogression.isUpperTriangular_iff {r : ℕ} (P₀ : Nilprogression G r)
    (C : ℝ) : P₀.IsUpperTriangular C ↔ ∀ i j : Fin r, i < j → ∀ b₁ b₂ : Bool,
      ⁅signedGen (P₀.gen i) b₁, signedGen (P₀.gen j) b₂⁆ ∈
        noncommProgression (tailGen P₀.gen j) (tailScale P₀.scale C i j) := Iff.rfl

/-- `P₀` is a step-$s$ nilprogression in $C$-normal form ($C \ge 1$): step-$s$ nilpotent,
upper-triangular, injective on `orderedBox r P₀.scale C`, with bounded volume $|P_0|$. -/
def Nilprogression.IsInNormalForm {r : ℕ} (P₀ : Nilprogression G r) (s : ℕ) (C : ℝ) : Prop :=
  1 ≤ C ∧ P₀.IsStepNilprogression s ∧ P₀.IsUpperTriangular C ∧
    Set.InjOn (evalOrderedBox P₀.gen) (orderedBox r P₀.scale C) ∧
    (P₀.progression.ncard : ℝ) ≤ C * ∏ i : Fin r, (2 * (⌊P₀.scale i⌋ : ℝ) + 1)

/-- Unfolding characterization of `Group.Nilprogression.IsInNormalForm`. -/
@[simp, grind =] theorem Nilprogression.isInNormalForm_iff {r : ℕ} (P₀ : Nilprogression G r)
    (s : ℕ) (C : ℝ) :
    P₀.IsInNormalForm s C ↔ 1 ≤ C ∧ P₀.IsStepNilprogression s ∧ P₀.IsUpperTriangular C ∧
      Set.InjOn (evalOrderedBox P₀.gen) (orderedBox r P₀.scale C) ∧
      (P₀.progression.ncard : ℝ) ≤ C * ∏ i : Fin r, (2 * (⌊P₀.scale i⌋ : ℝ) + 1) := Iff.rfl
end NilprogressionAPI
/-- Bundled rank-$r$ coset progression $(H, u_1, \dots, u_r, N_1, \dots, N_r)$ in a group `G`,
with subgroup fiber $H \le G$, normalizer generators $u_i \in N_G(H)$, and real scales $N_i$. -/
@[ext]
structure CosetNilprogression (G : Type*) [Group G] (r : ℕ) where
  /-- The subgroup $H \le G$ forming the coset fiber. -/
  finitePart : Subgroup G
  /-- The $r$-tuple of generators $(u_1, \dots, u_r)$ in the normalizer $N_G(H)$. -/
  normalizerGen : Fin r → Subgroup.normalizer (finitePart : Set G)
  /-- The $r$-tuple of real scales $(N_1, \dots, N_r)$. -/
  scale : Fin r → ℝ
section CosetNilprogressionAPI
variable {G : Type*} [Group G]

namespace CosetNilprogression
/-- For positive rank $r \ge 1$, `Group.CosetNilprogression` has distinct scale tuples. -/
instance instNontrivial {r : ℕ} [NeZero r] :
    Nontrivial (CosetNilprogression G r) :=
  ⟨⟨⊥, fun _ ↦ 1, fun _ ↦ 1⟩, ⟨⊥, fun _ ↦ 1, fun _ ↦ 2⟩, fun h ↦ by
    have h0 := congrFun (congrArg CosetNilprogression.scale h) ⟨0, NeZero.pos r⟩; norm_num at h0⟩
end CosetNilprogression
/-- Ambient generators $u_1, \dots, u_r \in G$ of a `Group.CosetNilprogression`. -/
def CosetNilprogression.ambientGen {r : ℕ} (D : CosetNilprogression G r) : Fin r → G :=
  fun i ↦ (D.normalizerGen i : G)

/-- Definitional unfolding of `Group.CosetNilprogression.ambientGen`. -/
theorem CosetNilprogression.ambientGen_def {r : ℕ} (D : CosetNilprogression G r) :
    D.ambientGen = fun i ↦ (D.normalizerGen i : G) := rfl

/-- Evaluation of `Group.CosetNilprogression.ambientGen` at index `i`. -/
@[simp, grind =] theorem CosetNilprogression.ambientGen_apply {r : ℕ} (D : CosetNilprogression G r)
    (i : Fin r) : D.ambientGen i = (D.normalizerGen i : G) := rfl

/-- Projected nilprogression $\overline{P}_0 = P(u_1 H, \dots, u_r H; N_1, \dots, N_r)$ in
$N_G(H) / H$. -/
def CosetNilprogression.quotientProgression {r : ℕ} (D : CosetNilprogression G r) :
    Nilprogression D.finitePart.normalizerQuotient r where
  gen i := D.finitePart.normalizerQuotientMk (D.normalizerGen i)
  scale := D.scale

/-- Definitional unfolding of `Group.CosetNilprogression.quotientProgression`. -/
theorem CosetNilprogression.quotientProgression_def {r : ℕ} (D : CosetNilprogression G r) :
    D.quotientProgression =
      ⟨fun i ↦ D.finitePart.normalizerQuotientMk (D.normalizerGen i), D.scale⟩ := rfl

/-- Generators of `Group.CosetNilprogression.quotientProgression`. -/
@[simp, grind =] theorem CosetNilprogression.quotientProgression_gen {r : ℕ}
    (D : CosetNilprogression G r) (i : Fin r) :
    D.quotientProgression.gen i = D.finitePart.normalizerQuotientMk (D.normalizerGen i) := rfl

/-- Scale tuple of `Group.CosetNilprogression.quotientProgression`. -/
@[simp, grind =] theorem CosetNilprogression.quotientProgression_scale {r : ℕ}
    (D : CosetNilprogression G r) : D.quotientProgression.scale = D.scale := rfl

/-- Ambient subset $P = H \cdot P(u_1, \dots, u_r; N_1, \dots, N_r) \subseteq G$ of `D`. -/
def CosetNilprogression.carrier {r : ℕ} (D : CosetNilprogression G r) : Set G :=
  (D.finitePart : Set G) * noncommProgression D.ambientGen D.scale

/-- Definitional unfolding of `Group.CosetNilprogression.carrier`. -/
theorem CosetNilprogression.carrier_def {r : ℕ} (D : CosetNilprogression G r) :
    D.carrier = (D.finitePart : Set G) * noncommProgression D.ambientGen D.scale := rfl

/-- A rank-$0$ `Group.CosetNilprogression` has carrier equal to `D.finitePart`. -/
@[simp, grind =] theorem CosetNilprogression.carrier_zero (D : CosetNilprogression G 0) :
    D.carrier = (D.finitePart : Set G) := by simp [carrier, noncommProgression_zero]

/-- Quotient preimage identity $\pi_H^{-1}(\overline{P}_0) = H \cdot P(u; N)$ inside $N_G(H)$. -/
theorem CosetNilprogression.image_preimage_quotientProgression_eq_carrier {r : ℕ}
    (D : CosetNilprogression G r) :
    Subtype.val '' (D.finitePart.normalizerQuotientMk ⁻¹' D.quotientProgression.progression) =
      D.carrier := by
  have hq : D.quotientProgression.progression =
      D.finitePart.normalizerQuotientMk '' noncommProgression D.normalizerGen D.scale :=
    (image_noncommProgression D.finitePart.normalizerQuotientMk D.normalizerGen D.scale).symm
  have hamb : Subtype.val '' noncommProgression D.normalizerGen D.scale =
      noncommProgression D.ambientGen D.scale :=
    image_noncommProgression (Subgroup.normalizer (D.finitePart : Set G)).subtype
      D.normalizerGen D.scale
  rw [hq, CosetNilprogression.carrier_def, ← hamb]
  ext g; simp only [Set.mem_image, Set.mem_preimage, Set.mem_mul]
  constructor
  · rintro ⟨x, ⟨y, hy, hyx⟩, rfl⟩
    have h1 : D.finitePart.normalizerQuotientMk (x * y⁻¹) = 1 := by
      rw [map_mul, map_inv, hyx, mul_inv_cancel]
    have hinv : ((x * y⁻¹ : Subgroup.normalizer (D.finitePart : Set G)) : G) ∈ D.finitePart :=
      (D.finitePart.normalizerQuotientMk_eq_one_iff (x * y⁻¹)).mp h1
    exact ⟨_, hinv, (y : G), ⟨y, hy, rfl⟩, by simp [mul_assoc]⟩
  · rintro ⟨h, hh, _, ⟨y, hy, rfl⟩, rfl⟩
    let h' : Subgroup.normalizer (D.finitePart : Set G) := ⟨h, Subgroup.le_normalizer hh⟩
    exact ⟨h' * y, ⟨y, hy, by simpa [h', Subgroup.mem_subgroupOf] using hh⟩, rfl⟩

/-- Symmetry of the ambient carrier $H \cdot P(u; N)$ of a `Group.CosetNilprogression`. -/
@[simp, grind =] theorem CosetNilprogression.inv_carrier {r : ℕ} (D : CosetNilprogression G r) :
    D.carrier⁻¹ = D.carrier := by
  rw [← D.image_preimage_quotientProgression_eq_carrier]
  ext g; simp only [Set.mem_inv, Set.mem_image, Set.mem_preimage]
  refine ⟨fun ⟨x, hx, hgx⟩ ↦ ⟨x⁻¹, ?_, by rw [Subgroup.coe_inv, hgx, inv_inv]⟩,
    fun ⟨x, hx, hgx⟩ ↦ ⟨x⁻¹, ?_, hgx ▸ (Subgroup.normalizer (D.finitePart : Set G)).coe_inv x⟩⟩ <;>
    rwa [map_inv, ← Set.mem_inv, D.quotientProgression.inv_progression]

/-- `D` is a coset nilprogression of rank $r$ and step $s$ in $C$-normal form if $H$ is finite and
`D.quotientProgression` is in $C$-normal form. -/
def CosetNilprogression.IsInNormalForm {r : ℕ} (D : CosetNilprogression G r) (s : ℕ) (C : ℝ) :
    Prop := (D.finitePart : Set G).Finite ∧ D.quotientProgression.IsInNormalForm s C

/-- Unfolding characterization of `Group.CosetNilprogression.IsInNormalForm`. -/
@[simp, grind =] theorem CosetNilprogression.isInNormalForm_iff {r : ℕ}
    (D : CosetNilprogression G r) (s : ℕ) (C : ℝ) :
    D.IsInNormalForm s C ↔
      (D.finitePart : Set G).Finite ∧ D.quotientProgression.IsInNormalForm s C := Iff.rfl

/-- Every `Group.CosetNilprogression` in $C$-normal form has a finite ambient carrier. -/
theorem CosetNilprogression.finite_carrier {r : ℕ} {D : CosetNilprogression G r} {s : ℕ} {C : ℝ}
    (hD : D.IsInNormalForm s C) : D.carrier.Finite :=
  hD.1.mul (finite_noncommProgression D.ambientGen D.scale)

/-- Set-level predicate: $P \subseteq G$ is a coset nilprogression of rank $r$ and step $s$ in
$C$-normal form. -/
def IsCosetNilprogressionInNormalForm (P : Set G) (r s : ℕ) (C : ℝ) : Prop :=
  ∃ D : CosetNilprogression G r, D.IsInNormalForm s C ∧ P = D.carrier

/-- Unfolding characterization of `Group.IsCosetNilprogressionInNormalForm`. -/
@[simp, grind =] theorem isCosetNilprogressionInNormalForm_iff (P : Set G) (r s : ℕ) (C : ℝ) :
    IsCosetNilprogressionInNormalForm P r s C ↔
      ∃ D : CosetNilprogression G r, D.IsInNormalForm s C ∧ P = D.carrier := Iff.rfl

/-- Every coset nilprogression in $C$-normal form is a finite subset of `G`. -/
theorem IsCosetNilprogressionInNormalForm.finite {P : Set G} {r s : ℕ} {C : ℝ}
    (hP : IsCosetNilprogressionInNormalForm P r s C) : P.Finite := by
  obtain ⟨D, hD, rfl⟩ := hP; exact D.finite_carrier hD

/-- Every coset nilprogression in $C$-normal form contains $1 \in G$. -/
theorem IsCosetNilprogressionInNormalForm.one_mem {P : Set G} {r s : ℕ} {C : ℝ}
    (hP : IsCosetNilprogressionInNormalForm P r s C) : (1 : G) ∈ P := by
  rcases hP with ⟨D, hD, rfl⟩
  exact ⟨1, D.finitePart.one_mem, 1,
    one_mem_noncommProgression D.ambientGen fun i ↦ zero_le_one.trans (hD.2.2.1.1 i), mul_one 1⟩

/-- Every coset nilprogression in $C$-normal form is symmetric ($P^{-1} = P$). -/
theorem IsCosetNilprogressionInNormalForm.inv_eq_self {P : Set G} {r s : ℕ} {C : ℝ}
    (hP : IsCosetNilprogressionInNormalForm P r s C) : P⁻¹ = P := by
  rcases hP with ⟨D, -, rfl⟩; exact D.inv_carrier
end CosetNilprogressionAPI
end Group
/-! ### Domain-Authentic `[Nontrivial]` Witnesses -/

section CosetNilprogressionWitnesses
namespace Group

/-- Rank-$1$ coset nilprogression witness on `Multiplicative ℤ` with $H = \bot$,
$u_0 = \mathrm{ofAdd}\ 1$, and $N_0 = 1$. -/
def intCosetNilprogressionWitness : CosetNilprogression (Multiplicative ℤ) 1 where
  finitePart := ⊥
  normalizerGen _ := ⟨Multiplicative.ofAdd 1, Subgroup.mem_normalizer_iff.mpr (by simp)⟩
  scale _ := 1

/-- The finite part of `Group.intCosetNilprogressionWitness` is `⊥`. -/
@[simp, grind =] theorem intCosetNilprogressionWitness_finitePart :
    intCosetNilprogressionWitness.finitePart = ⊥ := rfl

/-- The scale of `Group.intCosetNilprogressionWitness` equals `1`. -/
@[simp, grind =] theorem intCosetNilprogressionWitness_scale_apply (i : Fin 1) :
    intCosetNilprogressionWitness.scale i = 1 := rfl

/-- Positive `[Nontrivial]` witness: `Group.intCosetNilprogressionWitness` is in $1$-normal form. -/
theorem isInNormalForm_intCosetNilprogressionWitness :
    intCosetNilprogressionWitness.IsInNormalForm 1 1 := by
  refine ⟨by simp, le_rfl,
    ⟨fun _ ↦ le_rfl, isNilpotentOfStep_one_of_commGroup _⟩, fun i j hij ↦ by omega, ?_, ?_⟩
  · let u := intCosetNilprogressionWitness.quotientProgression.gen
    let liftHom : intCosetNilprogressionWitness.finitePart.normalizerQuotient →*
        Multiplicative ℤ :=
      QuotientGroup.lift _ (Subgroup.subtype _) fun _ hx ↦ Subgroup.mem_bot.mp hx
    have hlift0 : Multiplicative.toAdd (liftHom (u 0)) = 1 := rfl
    have heval : ∀ n : Fin 1 → ℤ,
        Multiplicative.toAdd (liftHom (evalOrderedBox u n)) = n 0 := fun n ↦ by
      have hprod : evalOrderedBox u n = u 0 ^ n 0 := mul_one (u 0 ^ n 0)
      rw [hprod, map_zpow, toAdd_zpow, hlift0, smul_eq_mul, mul_one]
    intro n₁ _ n₂ _ heq; ext i; fin_cases i
    exact (heval n₁).symm.trans
      ((congrArg (fun g ↦ Multiplicative.toAdd (liftHom g)) heq).trans (heval n₂))
  · let u := intCosetNilprogressionWitness.quotientProgression.gen
    have hcnt : ∀ v : List (Fin 1 × Bool), (v.countP fun p ↦ p.1 == 0) = v.length := fun v ↦ by
      induction v with
      | nil => rfl
      | cons hd tl ih =>
        rw [List.countP_cons, List.length_cons, ih]; simp [Subsingleton.elim hd.1 0]
    have hsub : noncommProgression u (fun _ ↦ 1) ⊆ {1, u 0, (u 0)⁻¹} := by
      rintro _ ⟨w, hw, rfl⟩
      have hw0 : ((w.countP fun p ↦ p.1 == 0) : ℤ) ≤ 1 := by simpa using hw 0
      have hlen : w.length ≤ 1 := by have := hcnt w; omega
      rcases w with _ | ⟨⟨i, (_ | _)⟩, _ | _⟩
      · exact Or.inl rfl
      · fin_cases i; exact Or.inr (Or.inr (mul_one _))
      · simp at hlen
      · fin_cases i; exact Or.inr (Or.inl (mul_one _))
      · simp at hlen
    have hncard : (noncommProgression u (fun _ ↦ 1)).ncard ≤ 3 :=
      (Set.ncard_le_ncard hsub ((Set.finite_singleton _).insert _ |>.insert _)).trans
        ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (Set.ncard_singleton _).le 1)) 1))
    dsimp only [Nilprogression.progression, CosetNilprogression.quotientProgression,
      intCosetNilprogressionWitness]
    have hrhs : (1 : ℝ) * ∏ _ : Fin 1, (2 * (⌊(1 : ℝ)⌋ : ℝ) + 1) = 3 := by norm_num
    rw [hrhs]; exact_mod_cast hncard

/-- Positive `[Nontrivial]` witness for `Group.Nilprogression.IsInNormalForm`. -/
theorem isInNormalForm_quotientProgression_intCosetNilprogressionWitness :
    intCosetNilprogressionWitness.quotientProgression.IsInNormalForm 1 1 :=
  isInNormalForm_intCosetNilprogressionWitness.2

/-- Set-level positive `[Nontrivial]` witness for `Group.IsCosetNilprogressionInNormalForm`. -/
theorem isCosetNilprogressionInNormalForm_intWitness :
    IsCosetNilprogressionInNormalForm intCosetNilprogressionWitness.carrier 1 1 1 :=
  ⟨intCosetNilprogressionWitness, isInNormalForm_intCosetNilprogressionWitness, rfl⟩

/-- Negative `[Nontrivial]` witness: `Set.univ : Set (Multiplicative ℤ)` is not in normal form. -/
theorem not_isCosetNilprogressionInNormalForm_univ_int (r s : ℕ) (C : ℝ) :
    ¬ IsCosetNilprogressionInNormalForm (Set.univ : Set (Multiplicative ℤ)) r s C :=
  fun h ↦ Set.infinite_univ h.finite

/-- The empty subset of `G` is never a coset nilprogression in $C$-normal form. -/
theorem not_isCosetNilprogressionInNormalForm_empty (G : Type*) [Group G] (r s : ℕ) (C : ℝ) :
    ¬ IsCosetNilprogressionInNormalForm (∅ : Set G) r s C :=
  fun h ↦ Set.notMem_empty 1 h.one_mem

/-- Coset progression on `Multiplicative ℤ` with infinite fiber $H = \top$. -/
def topCosetNilprogressionWitness : CosetNilprogression (Multiplicative ℤ) 1 where
  finitePart := ⊤
  normalizerGen _ := ⟨1, Subgroup.le_normalizer (Subgroup.mem_top 1)⟩
  scale _ := 1

/-- The finite part of `Group.topCosetNilprogressionWitness` is `⊤`. -/
@[simp, grind =] theorem topCosetNilprogressionWitness_finitePart :
    topCosetNilprogressionWitness.finitePart = ⊤ := rfl

/-- The scale of `Group.topCosetNilprogressionWitness` equals `1`. -/
@[simp, grind =] theorem topCosetNilprogressionWitness_scale_apply (i : Fin 1) :
    topCosetNilprogressionWitness.scale i = 1 := rfl

/-- Negative `[Nontrivial]` witness for `Group.CosetNilprogression.IsInNormalForm` at $H = \top$. -/
theorem not_isInNormalForm_topCosetNilprogressionWitness (s : ℕ) (C : ℝ) :
    ¬ topCosetNilprogressionWitness.IsInNormalForm s C := fun h ↦
  Set.infinite_univ (by simpa [topCosetNilprogressionWitness_finitePart] using h.1)

/-- Negative `[Nontrivial]` witness for `Group.Nilprogression.IsStepNilprogression` at $N_0 = 0$. -/
theorem not_isStepNilprogression_zero_scale :
    ¬ (⟨fun _ ↦ (1 : Multiplicative ℤ), fun _ ↦ 0⟩ :
        Nilprogression (Multiplicative ℤ) 1).IsStepNilprogression 1 := by
  intro h; have h0 : (1 : ℝ) ≤ 0 := h.1 0; linarith

/-- Rank-$2$ nilprogression witness on `Multiplicative ℤ × Multiplicative ℤ`. -/
def intRankTwoNilprogressionWitness :
    Nilprogression (Multiplicative ℤ × Multiplicative ℤ) 2 where
  gen i := if i = 0 then (Multiplicative.ofAdd 1, 1) else (1, Multiplicative.ofAdd 1)
  scale _ := 1

/-- The scale of `Group.intRankTwoNilprogressionWitness` equals `1`. -/
@[simp, grind =] theorem intRankTwoNilprogressionWitness_scale_apply (i : Fin 2) :
    intRankTwoNilprogressionWitness.scale i = 1 := rfl

/-- Positive `[Nontrivial]` witness for `Group.Nilprogression.IsStepNilprogression` at rank $2$. -/
theorem isStepNilprogression_intRankTwoNilprogressionWitness :
    intRankTwoNilprogressionWitness.IsStepNilprogression 1 :=
  ⟨fun _ ↦ le_rfl, isNilpotentOfStep_one_of_commGroup _⟩

/-- Positive `[Nontrivial]` witness for `Group.Nilprogression.IsUpperTriangular` at rank $2$. -/
theorem isUpperTriangular_intRankTwoNilprogressionWitness :
    intRankTwoNilprogressionWitness.IsUpperTriangular 1 := by
  intro i j _ b₁ b₂
  have hcomm : ⁅signedGen (intRankTwoNilprogressionWitness.gen i) b₁,
      signedGen (intRankTwoNilprogressionWitness.gen j) b₂⁆ = 1 := by
    rw [commutatorElement_def, mul_comm (signedGen _ b₁)]; group
  rw [hcomm]; exact one_mem_noncommProgression _ fun _ ↦ by simp

/-- Rank-$2$ progression on `FreeGroup (Fin 2)` failing step nilpotency and upper-triangularity. -/
def freeGroupRankTwoNilprogressionWitness : Nilprogression (FreeGroup (Fin 2)) 2 where
  gen i := FreeGroup.of i
  scale _ := 1

/-- The `i`-th generator of `Group.freeGroupRankTwoNilprogressionWitness` is `FreeGroup.of i`. -/
@[simp, grind =] theorem freeGroupRankTwoNilprogressionWitness_gen (i : Fin 2) :
    freeGroupRankTwoNilprogressionWitness.gen i = FreeGroup.of i := rfl

/-- The scale of `Group.freeGroupRankTwoNilprogressionWitness` equals `1`. -/
@[simp, grind =] theorem freeGroupRankTwoNilprogressionWitness_scale_apply (i : Fin 2) :
    freeGroupRankTwoNilprogressionWitness.scale i = 1 := rfl

private lemma freeGroup_of_zero_mul_of_one_ne :
    FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 ≠ FreeGroup.of 1 * FreeGroup.of 0 := by
  intro heq
  let φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i ↦ if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
  have hφ := Equiv.Perm.ext_iff.mp (congrArg φ heq) 0
  simp only [φ, map_mul, FreeGroup.lift_apply_of] at hφ
  revert hφ; decide

/-- Negative `[Nontrivial]` witness: free generators of `FreeGroup (Fin 2)` fail
`Group.Nilprogression.IsStepNilprogression` for every step $s \in \mathbb{N}$. -/
theorem not_isStepNilprogression_freeGroupRankTwoNilprogressionWitness (s : ℕ) :
    ¬ freeGroupRankTwoNilprogressionWitness.IsStepNilprogression s := by
  intro h
  have htop : freeGroupRankTwoNilprogressionWitness.subgroup = ⊤ :=
    FreeGroup.closure_range_of (Fin 2)
  let eG := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
  have hnilG : IsNilpotentOfStep (FreeGroup (Fin 2)) s := (isNilpotentOfStep_congr eG).mp h.2
  exact not_isVirtuallyNilpotent_freeGroup_fin_two hnilG.isNilpotent.isVirtuallyNilpotent

/-- Negative `[Nontrivial]` witness: free generators of `FreeGroup (Fin 2)` fail
`Group.Nilprogression.IsUpperTriangular`. -/
theorem not_isUpperTriangular_freeGroupRankTwoNilprogressionWitness :
    ¬ freeGroupRankTwoNilprogressionWitness.IsUpperTriangular 1 := by
  intro h; rcases h 0 1 (by decide) true true with ⟨w, -, hw⟩
  have hnil : w = [] := by cases w with | nil => rfl | cons hd _ => exact Fin.elim0 hd.1
  rw [hnil] at hw
  exact freeGroup_of_zero_mul_of_one_ne (commutatorElement_eq_one_iff_mul_comm.mp hw.symm)

/-- Negative `[Nontrivial]` witness: `Group.freeGroupRankTwoNilprogressionWitness` is not in
$1$-normal form for any step $s \in \mathbb{N}$. -/
theorem not_isInNormalForm_freeGroupRankTwoNilprogressionWitness (s : ℕ) :
    ¬ freeGroupRankTwoNilprogressionWitness.IsInNormalForm s 1 :=
  fun h ↦ not_isUpperTriangular_freeGroupRankTwoNilprogressionWitness h.2.2.1

end Group
end CosetNilprogressionWitnesses

end

