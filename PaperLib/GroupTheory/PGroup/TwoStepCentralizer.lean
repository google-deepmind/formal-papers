module

public import PaperLib.GroupTheory.PGroup.MaximalClass
public import PaperLib.GroupTheory.PGroup.MaximalClassBlackburn

import Mathlib.GroupTheory.IndexNormal

/-!
# Two-Step Centralizers and Exceptional Maximal-Class $p$-Groups

Following Blackburn (1958) and Leedham-Green--McKay, let $P$ be a maximal-class $p$-group of order
$p^n$ ($p$ prime, $n \ge 4$). Building on `Subgroup.centralizerMod` and `Group.twoStepCentralizer`
from `PaperLib.GroupTheory.PGroup.MaximalClassBlackburn`, the $2$-step centralizers of $P$ are the
normal subgroups
\[
  C_P\bigl(\gamma_{k+1}(P) / \gamma_{k+3}(P)\bigr)
  = C_P\bigl(\mathrm{lowerCentralSeries}\;\top\;k /
      \mathrm{lowerCentralSeries}\;\top\;(k + 2)\bigr)
  \qquad (1 \le k \le n - 3),
\]
equivalently $C_P(\gamma_i(P) / \gamma_{i+2}(P))$ for $2 \le i = k + 1 \le n - 2$ (with $k = 1$,
i.e. $i = 2$, being Blackburn's chief centralizer $P_1$). A maximal-class $p$-group of order $p^n$
($n \ge 4$) is *exceptional* when it possesses more than one $2$-step centralizer.

We establish:
1. **Two-step centralizer transport and sets**: `Group.map_twoStepCentralizer` and
   `IsMaximalClassPGroup.twoStepCentralizerSet P n` (together with its $1$-based indexing
   equivalence), plus index-$p$ coatom maximality and Frattini/commutator containment.
2. **Exceptional maximal-class $p$-groups (`PaperLib.IsExceptionalMaximalClassPGroup`)**:
   equivalence with the $1$-based definition and with
   $1 < |\mathrm{twoStepCentralizerSet}\;P\;n|$, `MulEquiv` invariance, projection to
   `IsMaximalClassPGroup`, and the sharpness bound $n \ge 5$ (no maximal-class group of order
   $p^3$ or $p^4$ is exceptional). `PaperLib.IsExceptionalMaximalClassPGroup` bundles `p.Prime` to
   exclude degenerate witnesses at `p = 0` or composite `p`.
3. **Dihedral negative family and order-$5^6$ positive witness**: for all $m \ge 2$, every
   $2$-step centralizer of `DihedralGroup (2 ^ m)` equals the rotation subgroup
   $\langle r \rangle$, so no dihedral $2$-group is exceptional; conversely, an explicit
   unitriangular-symplectic group of order $5^6$ has maximal class with distinct $2$-step
   centralizers at $k = 1$ and $k = 3$, proving `exists_isExceptionalMaximalClassPGroup_five`.

## Main declarations

* `Group.map_twoStepCentralizer`,
  `IsMaximalClassPGroup.twoStepCentralizerSet`, `IsMaximalClassPGroup.twoStepCentralizerSet_def`,
  `IsMaximalClassPGroup.mem_twoStepCentralizerSet_iff`,
  `IsMaximalClassPGroup.mem_twoStepCentralizerSet_iff_one_based`: $0$-based and $1$-based
  two-step centralizer API.
* `IsMaximalClassPGroup.index_twoStepCentralizer_eq_prime`,
  `IsMaximalClassPGroup.natCard_lcsTwoStepCentralizer`,
  `IsMaximalClassPGroup.isCoatom_twoStepCentralizer`,
  `IsMaximalClassPGroup.commutator_le_twoStepCentralizer`,
  `IsMaximalClassPGroup.frattini_le_twoStepCentralizer`: index-$p$ maximality of every two-step
  centralizer in a maximal-class $p$-group.
* `PaperLib.IsExceptionalMaximalClassPGroup`, `PaperLib.isExceptionalMaximalClassPGroup_def`,
  `PaperLib.isExceptionalMaximalClassPGroup_iff`,
  `PaperLib.isExceptionalMaximalClassPGroup_iff_one_based`,
  `PaperLib.isExceptionalMaximalClassPGroup_iff_one_lt_ncard`,
  `PaperLib.not_isExceptionalMaximalClassPGroup_of_not_prime`,
  `PaperLib.IsExceptionalMaximalClassPGroup.of_mulEquiv`,
  `PaperLib.isExceptionalMaximalClassPGroup_congr`,
  `PaperLib.IsExceptionalMaximalClassPGroup.prime`,
  `PaperLib.IsExceptionalMaximalClassPGroup.isMaximalClassPGroup`,
  `PaperLib.IsExceptionalMaximalClassPGroup.isPGroup`,
  `PaperLib.IsExceptionalMaximalClassPGroup.isNilpotent`,
  `PaperLib.IsExceptionalMaximalClassPGroup.finite`,
  `PaperLib.IsExceptionalMaximalClassPGroup.five_le_of_natCard_eq_pow`,
  `PaperLib.not_isExceptionalMaximalClassPGroup_of_natCard_eq_pow_le_four`,
  `PaperLib.not_isExceptionalMaximalClassPGroup_of_natCard_eq_pow_four`: canonical predicate,
  transfer, and order sharpness.
* `twoStepCentralizer_dihedralGroup_two_pow`,
  `PaperLib.not_isExceptionalMaximalClassPGroup_two_dihedralGroup_two_pow`,
  `exists_isExceptionalMaximalClassPGroup_five`: negative dihedral family and positive
  order-$5^6$ witness.

## References

* Patrick Serwene, *Proving a conjecture for fusion systems on a class of groups*,
  arXiv:2302.05203 (2023) (source licensed under CC BY 4.0).
-/

public section

open Subgroup
open scoped commutatorElement

/-! ### 1. Two-Step Centralizer Transport and Maximal-Class Index Properties -/

namespace Group

/-- Transport of `Group.twoStepCentralizer` along a multiplicative group equivalence. -/
theorem map_twoStepCentralizer {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    (Group.twoStepCentralizer G k).map e.toMonoidHom = Group.twoStepCentralizer H k := by
  have hmap : ∀ m : ℕ,
      (lowerCentralSeries (⊤ : Subgroup G) m).map e.toMonoidHom =
        lowerCentralSeries (⊤ : Subgroup H) m := fun m ↦ by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ e.surjective]
  have : ((lowerCentralSeries (⊤ : Subgroup G) (k + 2)).map e.toMonoidHom).Normal :=
    Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
  rw [Group.twoStepCentralizer_eq_centralizerMod, Subgroup.map_centralizerMod]
  ext x
  simp only [Subgroup.mem_centralizerMod_iff, Group.twoStepCentralizer_eq_centralizerMod, hmap]

end Group

namespace IsMaximalClassPGroup

/-- The set of two-step centralizers of a group $G$ of nominal order $p^n$ ($n \ge 4$):
`{ C | ∃ k, 1 ≤ k ∧ k ≤ n - 3 ∧ Group.twoStepCentralizer G k = C }`. -/
@[expose] def twoStepCentralizerSet (G : Type*) [Group G] (n : ℕ) : Set (Subgroup G) :=
  Group.twoStepCentralizer G '' Set.Icc 1 (n - 3)

/-- Unfolding equation for `IsMaximalClassPGroup.twoStepCentralizerSet`. -/
theorem twoStepCentralizerSet_def (G : Type*) [Group G] (n : ℕ) :
    twoStepCentralizerSet G n = Group.twoStepCentralizer G '' Set.Icc 1 (n - 3) :=
  rfl

/-- Membership characterization for `IsMaximalClassPGroup.twoStepCentralizerSet`. -/
theorem mem_twoStepCentralizerSet_iff {G : Type*} [Group G] {n : ℕ} {C : Subgroup G} :
    C ∈ twoStepCentralizerSet G n ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 3 ∧ Group.twoStepCentralizer G k = C := by
  simp only [twoStepCentralizerSet, Set.mem_image, Set.mem_Icc, and_assoc]

/-- $1$-based indexing characterization of `IsMaximalClassPGroup.twoStepCentralizerSet`:
$C \in \mathrm{twoStepCentralizerSet}(G, n)$ iff $C = C_G(\gamma_i(G) / \gamma_{i+2}(G))$ for
some $2 \le i \le n - 2$, where $\gamma_i(G) = \mathrm{lowerCentralSeries}\;\top\;(i - 1)$. -/
theorem mem_twoStepCentralizerSet_iff_one_based {G : Type*} [Group G] {n : ℕ}
    {C : Subgroup G} :
    C ∈ twoStepCentralizerSet G n ↔
      ∃ i : ℕ, 2 ≤ i ∧ i ≤ n - 2 ∧
        Subgroup.centralizerMod (lowerCentralSeries (⊤ : Subgroup G) (i - 1))
          (lowerCentralSeries (⊤ : Subgroup G) (i + 1)) = C := by
  simp only [mem_twoStepCentralizerSet_iff]
  by_cases hn : 4 ≤ n
  · constructor
    · rintro ⟨k, hk1, hkn, rfl⟩
      refine ⟨k + 1, by omega, by omega, ?_⟩
      rw [Group.twoStepCentralizer_eq_centralizerMod, Nat.add_sub_cancel, add_assoc]
    · rintro ⟨i, hi2, hin, rfl⟩
      refine ⟨i - 1, by omega, by omega, ?_⟩
      rw [Group.twoStepCentralizer_eq_centralizerMod, show i - 1 + 2 = i + 1 by omega]
  · constructor
    · rintro ⟨k, hk1, hkn, -⟩; omega
    · rintro ⟨i, hi2, hin, -⟩; omega

section IndexTheorem

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime) with $1 \le k \le n - 3$, the
$k$-th two-step centralizer `Group.twoStepCentralizer G k` has exact index $p$ in $G$. -/
theorem index_twoStepCentralizer_eq_prime (hG : IsMaximalClassPGroup p G) {n k : ℕ}
    (hcard : Nat.card G = p ^ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 3) :
    (Group.twoStepCentralizer G k).index = p :=
  hG.index_twoStepCentralizer hcard (by omega) hk1 hkn

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime) with $1 \le k \le n - 3$, the
$k$-th two-step centralizer `Group.twoStepCentralizer G k` has exact order $p^{n-1}$. -/
theorem natCard_lcsTwoStepCentralizer (hG : IsMaximalClassPGroup p G) {n k : ℕ}
    (hcard : Nat.card G = p ^ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 3) :
    Nat.card ↥(Group.twoStepCentralizer G k) = p ^ (n - 1) :=
  hG.natCard_twoStepCentralizer hcard (by omega) hk1 hkn

/-- Every two-step centralizer `Group.twoStepCentralizer G k` ($1 \le k \le n - 3$) in a
maximal-class $p$-group $G$ of order $p^n$ ($p$ prime) is a maximal proper subgroup (`IsCoatom`). -/
theorem isCoatom_twoStepCentralizer (hG : IsMaximalClassPGroup p G) {n k : ℕ}
    (hcard : Nat.card G = p ^ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 3) :
    IsCoatom (Group.twoStepCentralizer G k) :=
  Subgroup.isCoatom_of_index_prime
    (by rw [hG.index_twoStepCentralizer_eq_prime hcard hk1 hkn]; exact Fact.out)

/-- Every two-step centralizer `Group.twoStepCentralizer G k` ($1 \le k \le n - 3$) in a
maximal-class $p$-group $G$ of order $p^n$ ($p$ prime) contains the commutator subgroup $[G, G]$. -/
theorem commutator_le_twoStepCentralizer (hG : IsMaximalClassPGroup p G) {n k : ℕ}
    (hcard : Nat.card G = p ^ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 3) :
    commutator G ≤ Group.twoStepCentralizer G k := by
  have hcyc : IsCyclic (G ⧸ Group.twoStepCentralizer G k) :=
    isCyclic_of_prime_card (p := p)
      (by rw [← Subgroup.index_eq_card, hG.index_twoStepCentralizer_eq_prime hcard hk1 hkn])
  have : CommGroup (G ⧸ Group.twoStepCentralizer G k) := hcyc.commGroup
  have hle := Group.Abelianization.commutator_le_ker
    (QuotientGroup.mk' (Group.twoStepCentralizer G k))
  rwa [QuotientGroup.ker_mk'] at hle

/-- Every two-step centralizer `Group.twoStepCentralizer G k` ($1 \le k \le n - 3$) in a
maximal-class $p$-group $G$ of order $p^n$ ($p$ prime) contains the Frattini subgroup
$\Phi(G)$. -/
theorem frattini_le_twoStepCentralizer (hG : IsMaximalClassPGroup p G) {n k : ℕ}
    (hcard : Nat.card G = p ^ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 3) :
    frattini G ≤ Group.twoStepCentralizer G k :=
  hG.frattini_eq_commutator ▸ hG.commutator_le_twoStepCentralizer hcard hk1 hkn

end IndexTheorem

end IsMaximalClassPGroup

/-! ### 2. Exceptional Maximal-Class $p$-Groups (`PaperLib.IsExceptionalMaximalClassPGroup`) -/

namespace PaperLib

/-- Canonical predicate for an **exceptional maximal-class $p$-group**: $p$ is prime and $P$ is a
maximal-class $p$-group of order $p^n$ ($n \ge 4$) having at least two distinct two-step
centralizers $C_P(\gamma_{k+1}(P) / \gamma_{k+3}(P))$ for $1 \le k \le n - 3$ (equivalently
$C_P(\gamma_i(P) / \gamma_{i+2}(P))$ for $2 \le i \le n - 2$ in standard $1$-based indexing).

Bundling `p.Prime` rules out degenerate witnesses at `p = 0` (infinite nilpotent groups) and
composite `p`. -/
@[expose] def IsExceptionalMaximalClassPGroup (p : ℕ) (P : Type*) [Group P] : Prop :=
  p.Prime ∧
    ∃ n : ℕ, 4 ≤ n ∧ Nat.card P = p ^ n ∧ Group.nilpotencyClass P = n - 1 ∧
      ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ k₁ ≤ n - 3 ∧ 1 ≤ k₂ ∧ k₂ ≤ n - 3 ∧
        Group.twoStepCentralizer P k₁ ≠ Group.twoStepCentralizer P k₂

/-- Unfolding equation for `PaperLib.IsExceptionalMaximalClassPGroup`. -/
theorem isExceptionalMaximalClassPGroup_def (p : ℕ) (P : Type*) [Group P] :
    PaperLib.IsExceptionalMaximalClassPGroup p P =
      (p.Prime ∧
        ∃ n : ℕ, 4 ≤ n ∧ Nat.card P = p ^ n ∧ Group.nilpotencyClass P = n - 1 ∧
          ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ k₁ ≤ n - 3 ∧ 1 ≤ k₂ ∧ k₂ ≤ n - 3 ∧
            Group.twoStepCentralizer P k₁ ≠ Group.twoStepCentralizer P k₂) :=
  rfl

/-- Expanded characterization of `PaperLib.IsExceptionalMaximalClassPGroup`. -/
theorem isExceptionalMaximalClassPGroup_iff {p : ℕ} {P : Type*} [Group P] :
    PaperLib.IsExceptionalMaximalClassPGroup p P ↔
      p.Prime ∧
        ∃ n : ℕ, 4 ≤ n ∧ Nat.card P = p ^ n ∧ Group.nilpotencyClass P = n - 1 ∧
          ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ k₁ ≤ n - 3 ∧ 1 ≤ k₂ ∧ k₂ ≤ n - 3 ∧
            Group.twoStepCentralizer P k₁ ≠ Group.twoStepCentralizer P k₂ :=
  Iff.rfl

/-- $1$-based indexing characterization of `PaperLib.IsExceptionalMaximalClassPGroup`:
$C_P(\gamma_{i_1}(P)/\gamma_{i_1+2}(P)) \neq C_P(\gamma_{i_2}(P)/\gamma_{i_2+2}(P))$ for some
$2 \le i_1, i_2 \le n - 2$. -/
theorem isExceptionalMaximalClassPGroup_iff_one_based {p : ℕ} {P : Type*} [Group P] :
    PaperLib.IsExceptionalMaximalClassPGroup p P ↔
      p.Prime ∧
        ∃ n : ℕ, 4 ≤ n ∧ Nat.card P = p ^ n ∧ Group.nilpotencyClass P = n - 1 ∧
          ∃ i₁ i₂ : ℕ, 2 ≤ i₁ ∧ i₁ ≤ n - 2 ∧ 2 ≤ i₂ ∧ i₂ ≤ n - 2 ∧
            Subgroup.centralizerMod (lowerCentralSeries (⊤ : Subgroup P) (i₁ - 1))
              (lowerCentralSeries (⊤ : Subgroup P) (i₁ + 1)) ≠
            Subgroup.centralizerMod (lowerCentralSeries (⊤ : Subgroup P) (i₂ - 1))
              (lowerCentralSeries (⊤ : Subgroup P) (i₂ + 1)) := by
  rw [isExceptionalMaximalClassPGroup_iff]
  refine and_congr_right fun _ ↦
    exists_congr fun n ↦ and_congr_right fun hn ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨k₁, k₂, hk11, hk1n, hk21, hk2n, hne⟩
    refine ⟨k₁ + 1, k₂ + 1, by omega, by omega, by omega, by omega, ?_⟩
    simpa [Group.twoStepCentralizer_eq_centralizerMod, add_assoc] using hne
  · rintro ⟨i₁, i₂, hi12, hi1n, hi22, hi2n, hne⟩
    refine ⟨i₁ - 1, i₂ - 1, by omega, by omega, by omega, by omega, ?_⟩
    rw [Group.twoStepCentralizer_eq_centralizerMod, Group.twoStepCentralizer_eq_centralizerMod,
      show i₁ - 1 + 2 = i₁ + 1 by omega, show i₂ - 1 + 2 = i₂ + 1 by omega]
    exact hne

/-- Set-cardinality characterization of `PaperLib.IsExceptionalMaximalClassPGroup`: $p$ is prime
and there exists $n \ge 4$ with $|P| = p^n$, $\mathrm{cl}(P) = n - 1$, and
$1 < |\mathrm{twoStepCentralizerSet}\;P\;n|$. -/
theorem isExceptionalMaximalClassPGroup_iff_one_lt_ncard {p : ℕ} {P : Type*} [Group P] :
    PaperLib.IsExceptionalMaximalClassPGroup p P ↔
      p.Prime ∧
        ∃ n : ℕ, 4 ≤ n ∧ Nat.card P = p ^ n ∧ Group.nilpotencyClass P = n - 1 ∧
          1 < (IsMaximalClassPGroup.twoStepCentralizerSet P n).ncard := by
  rw [isExceptionalMaximalClassPGroup_iff]
  refine and_congr_right fun _ ↦
    exists_congr fun n ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
  have hfin : (IsMaximalClassPGroup.twoStepCentralizerSet P n).Finite :=
    (Set.finite_Icc 1 (n - 3)).image (Group.twoStepCentralizer P)
  rw [Set.one_lt_ncard_iff hfin]
  simp only [IsMaximalClassPGroup.mem_twoStepCentralizerSet_iff]
  constructor
  · rintro ⟨k₁, k₂, hk11, hk1n, hk21, hk2n, hne⟩
    exact ⟨Group.twoStepCentralizer P k₁, Group.twoStepCentralizer P k₂,
      ⟨k₁, hk11, hk1n, rfl⟩, ⟨k₂, hk21, hk2n, rfl⟩, hne⟩
  · rintro ⟨C₁, C₂, ⟨k₁, hk11, hk1n, rfl⟩, ⟨k₂, hk21, hk2n, rfl⟩, hne⟩
    exact ⟨k₁, k₂, hk11, hk1n, hk21, hk2n, hne⟩

/-- A non-prime modulus cannot witness `PaperLib.IsExceptionalMaximalClassPGroup`. -/
theorem not_isExceptionalMaximalClassPGroup_of_not_prime {p : ℕ} {P : Type*} [Group P]
    (hp : ¬ p.Prime) : ¬ PaperLib.IsExceptionalMaximalClassPGroup p P :=
  fun hP ↦ hp hP.1

/-- Transport of `PaperLib.IsExceptionalMaximalClassPGroup` along a multiplicative equivalence. -/
theorem IsExceptionalMaximalClassPGroup.of_mulEquiv {p : ℕ} {P Q : Type*} [Group P] [Group Q]
    (hP : PaperLib.IsExceptionalMaximalClassPGroup p P) (e : P ≃* Q) :
    PaperLib.IsExceptionalMaximalClassPGroup p Q := by
  obtain ⟨hp, n, hn, hcard, hcl, k₁, k₂, hk11, hk1n, hk21, hk2n, hne⟩ := hP
  have hmaxP : IsMaximalClassPGroup p P := isMaximalClassPGroup_iff.mpr ⟨n, by omega, hcard, hcl⟩
  have hnilP : Group.IsNilpotent P := hmaxP.isNilpotent
  have : Group.IsNilpotent Q := Group.nilpotent_of_mulEquiv e
  have hcardQ : Nat.card Q = p ^ n := (Nat.card_congr e.toEquiv.symm).trans hcard
  have hclQ : Group.nilpotencyClass Q = n - 1 := by
    have h1 : Group.nilpotencyClass Q ≤ Group.nilpotencyClass P :=
      Group.nilpotencyClass_le_of_surjective e.toMonoidHom e.surjective
    have h2 : Group.nilpotencyClass P ≤ Group.nilpotencyClass Q :=
      Group.nilpotencyClass_le_of_surjective e.symm.toMonoidHom e.symm.surjective
    omega
  refine ⟨hp, n, hn, hcardQ, hclQ, k₁, k₂, hk11, hk1n, hk21, hk2n, fun heq ↦ hne ?_⟩
  have hmap : (Group.twoStepCentralizer P k₁).map e.toMonoidHom =
      (Group.twoStepCentralizer P k₂).map e.toMonoidHom := by
    rw [Group.map_twoStepCentralizer, Group.map_twoStepCentralizer, heq]
  exact Subgroup.map_injective e.injective hmap

/-- Isomorphic groups are simultaneously exceptional maximal-class $p$-groups. -/
theorem isExceptionalMaximalClassPGroup_congr {p : ℕ} {P Q : Type*} [Group P] [Group Q]
    (e : P ≃* Q) :
    PaperLib.IsExceptionalMaximalClassPGroup p P ↔ PaperLib.IsExceptionalMaximalClassPGroup p Q :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

namespace IsExceptionalMaximalClassPGroup

variable {p : ℕ} {P : Type*} [Group P]

/-- The prime base of an exceptional maximal-class $p$-group is indeed prime. -/
theorem prime (hP : PaperLib.IsExceptionalMaximalClassPGroup p P) : p.Prime :=
  hP.1

/-- Every exceptional maximal-class $p$-group is a maximal-class $p$-group. -/
theorem isMaximalClassPGroup (hP : PaperLib.IsExceptionalMaximalClassPGroup p P) :
    IsMaximalClassPGroup p P := by
  obtain ⟨-, n, hn, hcard, hcl, -⟩ := hP
  exact isMaximalClassPGroup_iff.mpr ⟨n, by omega, hcard, hcl⟩

/-- Every exceptional maximal-class $p$-group is a $p$-group. -/
theorem isPGroup (hP : PaperLib.IsExceptionalMaximalClassPGroup p P) : IsPGroup p P :=
  hP.isMaximalClassPGroup.isPGroup

/-- Every exceptional maximal-class $p$-group is nilpotent. -/
theorem isNilpotent (hP : PaperLib.IsExceptionalMaximalClassPGroup p P) : Group.IsNilpotent P :=
  hP.isMaximalClassPGroup.isNilpotent

/-- Every exceptional maximal-class $p$-group is finite (no external `[Fact p.Prime]` needed). -/
theorem finite (hP : PaperLib.IsExceptionalMaximalClassPGroup p P) : Finite P := by
  have : Fact p.Prime := ⟨hP.1⟩
  exact hP.isMaximalClassPGroup.finite

/-- Sharpness of the order threshold: if $P$ is an exceptional maximal-class $p$-group of order
$p^n$, then $5 \le n$ (no external `[Fact p.Prime]` needed). -/
theorem five_le_of_natCard_eq_pow (hP : PaperLib.IsExceptionalMaximalClassPGroup p P)
    {n : ℕ} (hcard : Nat.card P = p ^ n) : 5 ≤ n := by
  obtain ⟨hp, m, hm, hcard', -, k₁, k₂, hk11, hk1n, hk21, hk2n, hne⟩ := hP
  have hnm : n = m :=
    Nat.pow_right_injective hp.two_le (hcard.symm.trans hcard')
  by_contra hlt
  have hm4 : m = 4 := by omega
  have hk1 : k₁ = 1 := by omega
  have hk2 : k₂ = 1 := by omega
  subst hk1 hk2
  exact hne rfl

end IsExceptionalMaximalClassPGroup

/-- No group of order $p^n$ with $n \le 4$ is an exceptional maximal-class $p$-group. -/
theorem not_isExceptionalMaximalClassPGroup_of_natCard_eq_pow_le_four {p : ℕ}
    {P : Type*} [Group P] {n : ℕ} (hcard : Nat.card P = p ^ n) (hn : n ≤ 4) :
    ¬ PaperLib.IsExceptionalMaximalClassPGroup p P := fun hP ↦ by
  have h5 := hP.five_le_of_natCard_eq_pow hcard
  omega

/-- No group of order $p^4$ is an exceptional maximal-class $p$-group. -/
theorem not_isExceptionalMaximalClassPGroup_of_natCard_eq_pow_four {p : ℕ}
    {P : Type*} [Group P] (hcard : Nat.card P = p ^ 4) :
    ¬ PaperLib.IsExceptionalMaximalClassPGroup p P :=
  not_isExceptionalMaximalClassPGroup_of_natCard_eq_pow_le_four hcard le_rfl

end PaperLib

/-! ### 3. Dihedral $2$-Groups (Negative Family) and an Order-$5^6$ Exceptional Witness -/

section DihedralWitness

private lemma zpowers_r_one_le_twoStepCentralizer (n k : ℕ) (hk : 1 ≤ k) :
    Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup n) ≤
      Group.twoStepCentralizer (DihedralGroup n) k := by
  intro g hg
  rw [Group.twoStepCentralizer_eq_centralizerMod, Subgroup.mem_centralizerMod_iff,
    DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow hk]
  intro h hh
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  rw [DihedralGroup.r_zpow, DihedralGroup.r_zpow]
  have hcomm : ⁅DihedralGroup.r (1 * (a : ZMod n)),
      DihedralGroup.r ((2 : ZMod n) ^ k * (b : ZMod n))⁆ = 1 := by
    simp only [commutatorElement_def, DihedralGroup.r_mul_r, DihedralGroup.inv_r,
      DihedralGroup.one_def, DihedralGroup.r.injEq]
    ring
  rw [hcomm]
  exact one_mem _

/-- For every $m \ge 2$ and $1 \le k \le m - 2$, the $k$-th two-step centralizer of
`DihedralGroup (2 ^ m)` is the index-$2$ rotation subgroup
`Subgroup.zpowers (DihedralGroup.r 1)`. -/
theorem twoStepCentralizer_dihedralGroup_two_pow {m k : ℕ} (hm : 2 ≤ m)
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 2) :
    Group.twoStepCentralizer (DihedralGroup (2 ^ m)) k =
      Subgroup.zpowers (DihedralGroup.r 1) := by
  refine le_antisymm ?_ (zpowers_r_one_le_twoStepCentralizer (2 ^ m) k hk1)
  have hsr_notMem : DihedralGroup.sr (0 : ZMod (2 ^ m)) ∉
      Group.twoStepCentralizer (DihedralGroup (2 ^ m)) k := by
    intro hmem
    rw [Group.twoStepCentralizer_eq_centralizerMod, Subgroup.mem_centralizerMod_iff,
      DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow hk1,
      DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow (by omega : 1 ≤ k + 2)] at hmem
    have hcomm := hmem (DihedralGroup.r ((2 : ZMod (2 ^ m)) ^ k)) (Subgroup.mem_zpowers _)
    have hcalc : ⁅DihedralGroup.sr (0 : ZMod (2 ^ m)),
        DihedralGroup.r ((2 : ZMod (2 ^ m)) ^ k)⁆ =
        DihedralGroup.r (-((2 : ZMod (2 ^ m)) ^ (k + 1))) := by
      simp only [commutatorElement_def, DihedralGroup.sr_mul_r, DihedralGroup.inv_sr,
        DihedralGroup.inv_r, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r,
        DihedralGroup.r.injEq, pow_succ']
      ring
    rw [hcalc] at hcomm
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hcomm
    rw [DihedralGroup.r_zpow, DihedralGroup.r.injEq] at hz
    have hzero : ((2 : ZMod (2 ^ m)) ^ (k + 1)) * (1 + 2 * (z : ZMod (2 ^ m))) = 0 := by
      calc
        ((2 : ZMod (2 ^ m)) ^ (k + 1)) * (1 + 2 * (z : ZMod (2 ^ m)))
            = (2 : ZMod (2 ^ m)) ^ (k + 1) + (2 : ZMod (2 ^ m)) ^ (k + 2) * z := by
              rw [pow_succ']; ring
        _ = (2 : ZMod (2 ^ m)) ^ (k + 1) + -((2 : ZMod (2 ^ m)) ^ (k + 1)) := by
              rw [hz.symm]
        _ = 0 := add_neg_cancel _
    have hdvd : ((2 ^ m : ℕ) : ℤ) ∣ (2 ^ (k + 1) : ℤ) * (1 + 2 * z) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact hzero
    have hpow_eq : ((2 ^ m : ℕ) : ℤ) = 2 ^ (k + 1) * 2 ^ (m - (k + 1)) := by
      norm_cast
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow_eq] at hdvd
    have hdvd2 : (2 ^ (m - (k + 1)) : ℤ) ∣ (1 + 2 * z) :=
      Int.dvd_of_mul_dvd_mul_left (by positivity) hdvd
    have h2dvd : (2 : ℤ) ∣ (1 + 2 * z) := by
      have hpow2 : (2 : ℤ) ∣ 2 ^ (m - (k + 1)) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m - (k + 1) by omega)
        rw [hd, pow_succ]
        exact dvd_mul_left 2 _
      exact dvd_trans hpow2 hdvd2
    omega
  intro g hg
  rcases g with i | i
  · exact Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℤ), by
      rw [DihedralGroup.r_zpow, one_mul]
      push_cast
      rw [ZMod.natCast_zmod_val]⟩
  · exfalso
    have hri : DihedralGroup.r i ∈ Group.twoStepCentralizer (DihedralGroup (2 ^ m)) k :=
      zpowers_r_one_le_twoStepCentralizer (2 ^ m) k hk1
        (Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℤ), by
          rw [DihedralGroup.r_zpow, one_mul]
          push_cast
          rw [ZMod.natCast_zmod_val]⟩)
    have hsr_eq : DihedralGroup.sr (0 : ZMod (2 ^ m)) =
        DihedralGroup.sr i * (DihedralGroup.r i)⁻¹ := by
      simp [DihedralGroup.inv_r, DihedralGroup.sr_mul_r]
    rw [hsr_eq] at hsr_notMem
    exact hsr_notMem (mul_mem hg (inv_mem hri))

/-- For every $m \ge 2$, the maximal-class $2$-group `DihedralGroup (2 ^ m)` is not
exceptional: all of its two-step centralizers coincide with
`Subgroup.zpowers (DihedralGroup.r 1)`. -/
theorem PaperLib.not_isExceptionalMaximalClassPGroup_two_dihedralGroup_two_pow {m : ℕ}
    (hm : 2 ≤ m) :
    ¬ PaperLib.IsExceptionalMaximalClassPGroup 2 (DihedralGroup (2 ^ m)) := by
  rintro ⟨-, n, hn, hcard, -, k₁, k₂, hk11, hk1n, hk21, hk2n, hne⟩
  have hcard' : Nat.card (DihedralGroup (2 ^ m)) = 2 ^ (m + 1) := by
    rw [DihedralGroup.nat_card, pow_succ']
  have hnm : n = m + 1 := Nat.pow_right_injective le_rfl (hcard.symm.trans hcard')
  subst hnm
  have hm3 : 3 ≤ m := by omega
  rw [twoStepCentralizer_dihedralGroup_two_pow hm hk11 (by omega),
    twoStepCentralizer_dihedralGroup_two_pow hm hk21 (by omega)] at hne
  exact hne rfl

end DihedralWitness

section ExceptionalWitness

@[ext]
private structure Ex5 where
  t : ZMod 5
  v0 : ZMod 5
  v1 : ZMod 5
  v2 : ZMod 5
  v3 : ZMod 5
  z : ZMod 5

private def ex5Shift (t : ZMod 5) (v0 v1 v2 v3 : ZMod 5) :
    ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 :=
  (v0, v1 + t * v0, v2 + t * v1 + 3 * t ^ 2 * v0,
    v3 + t * v2 + 3 * t ^ 2 * v1 + t ^ 3 * v0)

private def ex5Form (u0 u1 u2 u3 v0 v1 v2 v3 : ZMod 5) : ZMod 5 :=
  u0 * v3 - u1 * v2 + u2 * v1 - u3 * v0

private lemma zmod5_five : (5 : ZMod 5) = 0 := rfl

private lemma ex5Shift_zero (v0 v1 v2 v3 : ZMod 5) :
    ex5Shift 0 v0 v1 v2 v3 = (v0, v1, v2, v3) := by
  simp [ex5Shift]

private lemma ex5Shift_add (t₁ t₂ v0 v1 v2 v3 : ZMod 5) :
    let w := ex5Shift t₂ v0 v1 v2 v3
    ex5Shift t₁ w.1 w.2.1 w.2.2.1 w.2.2.2 = ex5Shift (t₁ + t₂) v0 v1 v2 v3 := by
  dsimp [ex5Shift]
  refine Prod.ext rfl (Prod.ext (by ring) (Prod.ext ?_ ?_))
  · apply sub_eq_zero.mp
    calc
      (v2 + t₂ * v1 + 3 * t₂ ^ 2 * v0 + t₁ * (v1 + t₂ * v0) + 3 * t₁ ^ 2 * v0) -
          (v2 + (t₁ + t₂) * v1 + 3 * (t₁ + t₂) ^ 2 * v0)
          = -(5 : ZMod 5) * (t₁ * t₂ * v0) := by ring
      _ = 0 := by rw [zmod5_five, neg_zero, zero_mul]
  · apply sub_eq_zero.mp
    calc
      (v3 + t₂ * v2 + 3 * t₂ ^ 2 * v1 + t₂ ^ 3 * v0 +
            t₁ * (v2 + t₂ * v1 + 3 * t₂ ^ 2 * v0) + 3 * t₁ ^ 2 * (v1 + t₂ * v0) +
            t₁ ^ 3 * v0) -
          (v3 + (t₁ + t₂) * v2 + 3 * (t₁ + t₂) ^ 2 * v1 + (t₁ + t₂) ^ 3 * v0)
          = (5 : ZMod 5) * (-(t₁ * t₂ * v1)) := by ring
      _ = 0 := by rw [zmod5_five, zero_mul]

private lemma ex5Form_shift (t u0 u1 u2 u3 v0 v1 v2 v3 : ZMod 5) :
    let u := ex5Shift t u0 u1 u2 u3
    let v := ex5Shift t v0 v1 v2 v3
    ex5Form u.1 u.2.1 u.2.2.1 u.2.2.2 v.1 v.2.1 v.2.2.1 v.2.2.2 =
      ex5Form u0 u1 u2 u3 v0 v1 v2 v3 := by
  dsimp [ex5Shift, ex5Form]
  apply sub_eq_zero.mp
  calc
    (u0 * (v3 + t * v2 + 3 * t ^ 2 * v1 + t ^ 3 * v0) -
        (u1 + t * u0) * (v2 + t * v1 + 3 * t ^ 2 * v0) +
        (u2 + t * u1 + 3 * t ^ 2 * u0) * (v1 + t * v0) -
        (u3 + t * u2 + 3 * t ^ 2 * u1 + t ^ 3 * u0) * v0) -
      (u0 * v3 - u1 * v2 + u2 * v1 - u3 * v0)
        = (5 : ZMod 5) * (t ^ 2 * (u0 * v1 - u1 * v0)) := by ring
    _ = 0 := by rw [zmod5_five, zero_mul]

private lemma ex5Form_add_left (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ZMod 5) :
    ex5Form (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) c0 c1 c2 c3 =
      ex5Form a0 a1 a2 a3 c0 c1 c2 c3 + ex5Form b0 b1 b2 b3 c0 c1 c2 c3 := by
  dsimp [ex5Form]; ring

private lemma ex5Form_add_right (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ZMod 5) :
    ex5Form a0 a1 a2 a3 (b0 + c0) (b1 + c1) (b2 + c2) (b3 + c3) =
      ex5Form a0 a1 a2 a3 b0 b1 b2 b3 + ex5Form a0 a1 a2 a3 c0 c1 c2 c3 := by
  dsimp [ex5Form]; ring

private instance : One Ex5 where
  one := ⟨0, 0, 0, 0, 0, 0⟩

private instance : Mul Ex5 where
  mul g h :=
    let w := ex5Shift g.t h.v0 h.v1 h.v2 h.v3
    ⟨g.t + h.t, g.v0 + w.1, g.v1 + w.2.1, g.v2 + w.2.2.1, g.v3 + w.2.2.2,
      g.z + h.z + ex5Form g.v0 g.v1 g.v2 g.v3 w.1 w.2.1 w.2.2.1 w.2.2.2⟩

private instance : Inv Ex5 where
  inv g :=
    let w := ex5Shift (-g.t) (-g.v0) (-g.v1) (-g.v2) (-g.v3)
    ⟨-g.t, w.1, w.2.1, w.2.2.1, w.2.2.2, -g.z⟩

private lemma ex5_one_t : (1 : Ex5).t = 0 := rfl

private lemma ex5_one_v0 : (1 : Ex5).v0 = 0 := rfl

private lemma ex5_one_v1 : (1 : Ex5).v1 = 0 := rfl

private lemma ex5_one_v2 : (1 : Ex5).v2 = 0 := rfl

private lemma ex5_one_v3 : (1 : Ex5).v3 = 0 := rfl

private lemma ex5_one_z : (1 : Ex5).z = 0 := rfl

private lemma ex5_mul_t (g h : Ex5) : (g * h).t = g.t + h.t := rfl

private lemma ex5_mul_v0 (g h : Ex5) : (g * h).v0 = g.v0 + h.v0 := rfl

private lemma ex5_mul_v1 (g h : Ex5) : (g * h).v1 = g.v1 + (h.v1 + g.t * h.v0) := rfl

private lemma ex5_mul_v2 (g h : Ex5) :
    (g * h).v2 = g.v2 + (h.v2 + g.t * h.v1 + 3 * g.t ^ 2 * h.v0) := rfl

private lemma ex5_mul_v3 (g h : Ex5) :
    (g * h).v3 = g.v3 + (h.v3 + g.t * h.v2 + 3 * g.t ^ 2 * h.v1 + g.t ^ 3 * h.v0) := rfl

private lemma ex5_mul_z (g h : Ex5) :
    (g * h).z = g.z + h.z + ex5Form g.v0 g.v1 g.v2 g.v3
      (ex5Shift g.t h.v0 h.v1 h.v2 h.v3).1
      (ex5Shift g.t h.v0 h.v1 h.v2 h.v3).2.1
      (ex5Shift g.t h.v0 h.v1 h.v2 h.v3).2.2.1
      (ex5Shift g.t h.v0 h.v1 h.v2 h.v3).2.2.2 := rfl

private lemma ex5_inv_t (g : Ex5) : (g⁻¹).t = -g.t := rfl

private lemma ex5_inv_v0 (g : Ex5) : (g⁻¹).v0 = -g.v0 := rfl

private lemma ex5_inv_v1 (g : Ex5) : (g⁻¹).v1 = -g.v1 + g.t * g.v0 := by
  change -g.v1 + -g.t * -g.v0 = -g.v1 + g.t * g.v0; ring

private lemma ex5_inv_v2 (g : Ex5) :
    (g⁻¹).v2 = -g.v2 + g.t * g.v1 - 3 * g.t ^ 2 * g.v0 := by
  change -g.v2 + -g.t * -g.v1 + 3 * (-g.t) ^ 2 * -g.v0 = -g.v2 + g.t * g.v1 - 3 * g.t ^ 2 * g.v0
  ring

private lemma ex5_inv_v3 (g : Ex5) :
    (g⁻¹).v3 = -g.v3 + g.t * g.v2 - 3 * g.t ^ 2 * g.v1 + g.t ^ 3 * g.v0 := by
  change -g.v3 + -g.t * -g.v2 + 3 * (-g.t) ^ 2 * -g.v1 + (-g.t) ^ 3 * -g.v0 =
    -g.v3 + g.t * g.v2 - 3 * g.t ^ 2 * g.v1 + g.t ^ 3 * g.v0
  ring

private lemma ex5_inv_z (g : Ex5) : (g⁻¹).z = -g.z := rfl

private instance : Group Ex5 where
  mul_assoc a b c := by
    have hshift : ∀ t x0 x1 x2 x3 y0 y1 y2 y3 : ZMod 5,
        let sx := ex5Shift t x0 x1 x2 x3
        let sy := ex5Shift t y0 y1 y2 y3
        ex5Shift t (x0 + y0) (x1 + y1) (x2 + y2) (x3 + y3) =
          (sx.1 + sy.1, sx.2.1 + sy.2.1, sx.2.2.1 + sy.2.2.1, sx.2.2.2 + sy.2.2.2) := by
      intro t x0 x1 x2 x3 y0 y1 y2 y3
      dsimp [ex5Shift]
      refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    have hsc := ex5Shift_add a.t b.t c.v0 c.v1 c.v2 c.v3
    have hlin := hshift a.t b.v0 b.v1 b.v2 b.v3
      (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).1 (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.1
      (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.2.1 (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.2.2
    have hform_shift := ex5Form_shift a.t b.v0 b.v1 b.v2 b.v3
      (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).1 (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.1
      (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.2.1 (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.2.2
    have hbc_shift : ex5Shift a.t (b * c).v0 (b * c).v1 (b * c).v2 (b * c).v3 =
        ((ex5Shift a.t b.v0 b.v1 b.v2 b.v3).1 + (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).1,
         (ex5Shift a.t b.v0 b.v1 b.v2 b.v3).2.1 +
           (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).2.1,
         (ex5Shift a.t b.v0 b.v1 b.v2 b.v3).2.2.1 +
           (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).2.2.1,
         (ex5Shift a.t b.v0 b.v1 b.v2 b.v3).2.2.2 +
           (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).2.2.2) := by
      change ex5Shift a.t (b.v0 + (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).1)
        (b.v1 + (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.1)
        (b.v2 + (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.2.1)
        (b.v3 + (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.2.2) = _
      rw [hlin, hsc]
    ext
    · simp only [ex5_mul_t]; ring
    · simp only [ex5_mul_v0]; ring
    · simp only [ex5_mul_v1, ex5_mul_t, ex5_mul_v0]; ring
    · apply sub_eq_zero.mp
      simp only [ex5_mul_v2, ex5_mul_v1, ex5_mul_v0, ex5_mul_t]
      calc
        _ = (5 : ZMod 5) * (a.t * b.t * c.v0) := by ring
        _ = 0 := by rw [zmod5_five, zero_mul]
    · apply sub_eq_zero.mp
      simp only [ex5_mul_v3, ex5_mul_v2, ex5_mul_v1, ex5_mul_v0, ex5_mul_t]
      calc
        _ = (5 : ZMod 5) * (a.t * b.t * c.v1) := by ring
        _ = 0 := by rw [zmod5_five, zero_mul]
    · simp only [ex5_mul_z, ex5_mul_t]
      change a.z + b.z + ex5Form a.v0 a.v1 a.v2 a.v3 _ _ _ _ + c.z +
          ex5Form (a.v0 + (ex5Shift a.t b.v0 b.v1 b.v2 b.v3).1)
            (a.v1 + (ex5Shift a.t b.v0 b.v1 b.v2 b.v3).2.1)
            (a.v2 + (ex5Shift a.t b.v0 b.v1 b.v2 b.v3).2.2.1)
            (a.v3 + (ex5Shift a.t b.v0 b.v1 b.v2 b.v3).2.2.2)
            (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).1
            (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).2.1
            (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).2.2.1
            (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).2.2.2 =
        a.z + (b.z + c.z + ex5Form b.v0 b.v1 b.v2 b.v3 _ _ _ _) +
          ex5Form a.v0 a.v1 a.v2 a.v3
            (ex5Shift a.t (b * c).v0 (b * c).v1 (b * c).v2 (b * c).v3).1
            (ex5Shift a.t (b * c).v0 (b * c).v1 (b * c).v2 (b * c).v3).2.1
            (ex5Shift a.t (b * c).v0 (b * c).v1 (b * c).v2 (b * c).v3).2.2.1
            (ex5Shift a.t (b * c).v0 (b * c).v1 (b * c).v2 (b * c).v3).2.2.2
      rw [hbc_shift, ex5Form_add_left, ex5Form_add_right, ← hsc, hform_shift]
      ring
  one_mul a := by
    ext
    · simp [ex5_mul_t, ex5_one_t]
    · simp [ex5_mul_v0, ex5_one_v0]
    · simp [ex5_mul_v1, ex5_one_v1, ex5_one_t]
    · simp [ex5_mul_v2, ex5_one_v2, ex5_one_t]
    · simp [ex5_mul_v3, ex5_one_v3, ex5_one_t]
    · simp [ex5_mul_z, ex5_one_z, ex5_one_v0, ex5_one_v1, ex5_one_v2, ex5_one_v3, ex5Form]
  mul_one a := by
    ext
    · simp [ex5_mul_t, ex5_one_t]
    · simp [ex5_mul_v0, ex5_one_v0]
    · simp [ex5_mul_v1, ex5_one_v1, ex5_one_v0]
    · simp [ex5_mul_v2, ex5_one_v2, ex5_one_v1, ex5_one_v0]
    · simp [ex5_mul_v3, ex5_one_v3, ex5_one_v2, ex5_one_v1, ex5_one_v0]
    · simp [ex5_mul_z, ex5_one_z, ex5_one_v0, ex5_one_v1, ex5_one_v2, ex5_one_v3,
        ex5Shift, ex5Form]
  inv_mul_cancel a := by
    ext
    · simp [ex5_mul_t, ex5_inv_t, ex5_one_t]
    · simp [ex5_mul_v0, ex5_inv_v0, ex5_one_v0]
    · simp only [ex5_mul_v1, ex5_inv_v1, ex5_inv_t, ex5_one_v1]; ring
    · simp only [ex5_mul_v2, ex5_inv_v2, ex5_inv_t, ex5_one_v2]; ring
    · simp only [ex5_mul_v3, ex5_inv_v3, ex5_inv_t, ex5_one_v3]; ring
    · simp only [ex5_mul_z, ex5_inv_z, ex5_inv_t, ex5_one_z, ex5Form, ex5Shift,
        ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3]
      ring

private def ex5Equiv : Ex5 ≃ ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 where
  toFun g := (g.t, g.v0, g.v1, g.v2, g.v3, g.z)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma natCard_ex5 : Nat.card Ex5 = 5 ^ 6 := by
  rw [Nat.card_congr ex5Equiv]
  norm_num

private def ex5τ : Ex5 := ⟨1, 0, 0, 0, 0, 0⟩

private def ex5x0 : Ex5 := ⟨0, 1, 0, 0, 0, 0⟩

private def ex5x1 : Ex5 := ⟨0, 0, 1, 0, 0, 0⟩

private def ex5x2 : Ex5 := ⟨0, 0, 0, 1, 0, 0⟩

private def ex5x3 : Ex5 := ⟨0, 0, 0, 0, 1, 0⟩

private def ex5zGen : Ex5 := ⟨0, 0, 0, 0, 0, 1⟩

private def ex5L1 : Subgroup Ex5 where
  carrier := { g | g.t = 0 ∧ g.v0 = 0 }
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := fun {a b} ha hb ↦
    ⟨by simp [ex5_mul_t, ha.1, hb.1], by simp [ex5_mul_v0, ha.2, hb.2]⟩
  inv_mem' := fun {a} ha ↦
    ⟨by simp [ex5_inv_t, ha.1], by simp [ex5_inv_v0, ha.2]⟩

private def ex5L2 : Subgroup Ex5 where
  carrier := { g | g.t = 0 ∧ g.v0 = 0 ∧ g.v1 = 0 }
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' := fun {a b} ha hb ↦
    ⟨by simp [ex5_mul_t, ha.1, hb.1],
     by simp [ex5_mul_v0, ha.2.1, hb.2.1],
     by simp [ex5_mul_v1, ha.1, ha.2.2, hb.2.2]⟩
  inv_mem' := fun {a} ha ↦
    ⟨by simp [ex5_inv_t, ha.1],
     by simp [ex5_inv_v0, ha.2.1],
     by simp [ex5_inv_v1, ha.1, ha.2.2]⟩

private def ex5L3 : Subgroup Ex5 where
  carrier := { g | g.t = 0 ∧ g.v0 = 0 ∧ g.v1 = 0 ∧ g.v2 = 0 }
  one_mem' := ⟨rfl, rfl, rfl, rfl⟩
  mul_mem' := fun {a b} ha hb ↦
    ⟨by simp [ex5_mul_t, ha.1, hb.1],
     by simp [ex5_mul_v0, ha.2.1, hb.2.1],
     by simp [ex5_mul_v1, ha.1, ha.2.2.1, hb.2.2.1],
     by simp [ex5_mul_v2, ha.1, ha.2.2.2, hb.2.2.2]⟩
  inv_mem' := fun {a} ha ↦
    ⟨by simp [ex5_inv_t, ha.1],
     by simp [ex5_inv_v0, ha.2.1],
     by simp [ex5_inv_v1, ha.1, ha.2.2.1],
     by simp [ex5_inv_v2, ha.1, ha.2.2.2]⟩

private def ex5L4 : Subgroup Ex5 where
  carrier := { g | g.t = 0 ∧ g.v0 = 0 ∧ g.v1 = 0 ∧ g.v2 = 0 ∧ g.v3 = 0 }
  one_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
  mul_mem' := fun {a b} ha hb ↦
    ⟨by simp [ex5_mul_t, ha.1, hb.1],
     by simp [ex5_mul_v0, ha.2.1, hb.2.1],
     by simp [ex5_mul_v1, ha.1, ha.2.2.1, hb.2.2.1],
     by simp [ex5_mul_v2, ha.1, ha.2.2.2.1, hb.2.2.2.1],
     by simp [ex5_mul_v3, ha.1, ha.2.2.2.2, hb.2.2.2.2]⟩
  inv_mem' := fun {a} ha ↦
    ⟨by simp [ex5_inv_t, ha.1],
     by simp [ex5_inv_v0, ha.2.1],
     by simp [ex5_inv_v1, ha.1, ha.2.2.1],
     by simp [ex5_inv_v2, ha.1, ha.2.2.2.1],
     by simp [ex5_inv_v3, ha.1, ha.2.2.2.2]⟩

private lemma ex5_commutator_t_v0 (x y : Ex5) :
    ⁅x, y⁆.t = 0 ∧ ⁅x, y⁆.v0 = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [commutatorElement_def, ex5_mul_t, ex5_inv_t]; ring
  · simp only [commutatorElement_def, ex5_mul_v0, ex5_inv_v0]; ring

private lemma ex5_commutator_L1 {x y : Ex5} (hx : x ∈ ex5L1) :
    ⁅x, y⁆ ∈ ex5L2 := by
  rcases ex5_commutator_t_v0 x y with ⟨ht, hv0⟩
  refine ⟨ht, hv0, ?_⟩
  rcases hx with ⟨hxt, hxv0⟩
  simp only [commutatorElement_def, ex5_mul_v1, ex5_mul_t,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, hxt, hxv0]
  ring

private lemma ex5_commutator_L2 {x y : Ex5} (hx : x ∈ ex5L2) :
    ⁅x, y⁆ ∈ ex5L3 := by
  have hx1 : x ∈ ex5L1 := ⟨hx.1, hx.2.1⟩
  rcases ex5_commutator_L1 hx1 with ⟨ht, hv0, hv1⟩
  refine ⟨ht, hv0, hv1, ?_⟩
  rcases hx with ⟨hxt, hxv0, hxv1⟩
  simp only [commutatorElement_def, ex5_mul_v2, ex5_mul_t,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, hxt, hxv0, hxv1]
  trans (-(5 : ZMod 5) * (y.v0 * y.t ^ 2))
  · ring
  · rw [zmod5_five, neg_zero, zero_mul]

private lemma ex5_commutator_L3 {x y : Ex5} (hx : x ∈ ex5L3) :
    ⁅x, y⁆ ∈ ex5L4 := by
  have hx2 : x ∈ ex5L2 := ⟨hx.1, hx.2.1, hx.2.2.1⟩
  rcases ex5_commutator_L2 hx2 with ⟨ht, hv0, hv1, hv2⟩
  refine ⟨ht, hv0, hv1, hv2, ?_⟩
  rcases hx with ⟨hxt, hxv0, hxv1, hxv2⟩
  simp only [commutatorElement_def, ex5_mul_v3, ex5_mul_t,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, hxt, hxv0, hxv1, hxv2]
  trans (-(5 : ZMod 5) * (y.v1 * y.t ^ 2))
  · ring
  · rw [zmod5_five, neg_zero, zero_mul]

private lemma ex5_commutator_L4 {x y : Ex5} (hx : x ∈ ex5L4) :
    ⁅x, y⁆ = 1 := by
  rcases hx with ⟨hxt, hxv0, hxv1, hxv2, hxv3⟩
  ext
  · simp [commutatorElement_def, ex5_mul_t, ex5_inv_t, ex5_one_t]
  · simp [commutatorElement_def, ex5_mul_v0, ex5_inv_v0, ex5_one_v0]
  · simp [commutatorElement_def, ex5_mul_v1, ex5_mul_t,
      ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_one_v1, hxt, hxv0, hxv1]
  · simp only [commutatorElement_def, ex5_mul_v2, ex5_mul_t,
      ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_one_v2, hxt, hxv0, hxv1, hxv2]
    trans (-(5 : ZMod 5) * (y.t ^ 2 * y.v0))
    · ring
    · rw [zmod5_five, neg_zero, zero_mul]
  · simp only [commutatorElement_def, ex5_mul_v3, ex5_mul_t,
      ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_one_v3,
      hxt, hxv0, hxv1, hxv2, hxv3]
    trans (-(5 : ZMod 5) * (y.t ^ 2 * y.v1))
    · ring
    · rw [zmod5_five, neg_zero, zero_mul]
  · simp only [commutatorElement_def, ex5_mul_z, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2,
      ex5_mul_v3, ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z,
      ex5_one_z, ex5Shift, ex5Form, hxt, hxv0, hxv1, hxv2, hxv3]
    ring

private lemma ex5_comm_τ_x2 : ⁅ex5τ, ex5x2⁆ = ex5x3 := by
  ext <;> simp [commutatorElement_def, ex5τ, ex5x2, ex5x3,
    ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z, ex5Shift, ex5Form]

private lemma ex5_comm_τ_x1 : ⁅ex5τ, ex5x1⁆ = ⟨0, 0, 0, 1, 3, 4⟩ := by
  ext <;> simp only [commutatorElement_def, ex5τ, ex5x1,
    ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z, ex5Shift, ex5Form] <;>
    decide

private lemma ex5_comm_τ_x0 : ⁅ex5τ, ex5x0⁆ = ⟨0, 0, 1, 3, 1, 1⟩ := by
  ext <;> simp only [commutatorElement_def, ex5τ, ex5x0,
    ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z, ex5Shift, ex5Form] <;>
    decide

private lemma ex5_comm_x0_x3 : ⁅ex5x0, ex5x3⁆ = ⟨0, 0, 0, 0, 0, 2⟩ := by
  ext <;> simp only [commutatorElement_def, ex5x0, ex5x3,
    ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z, ex5Shift, ex5Form] <;>
    decide

private lemma ex5_comm_x1_x2 : ⁅ex5x1, ex5x2⁆ = ⟨0, 0, 0, 0, 0, 3⟩ := by
  ext <;> simp only [commutatorElement_def, ex5x1, ex5x2,
    ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z, ex5Shift, ex5Form] <;>
    decide

private lemma ex5_comm_x2_x1 : ⁅ex5x2, ex5x1⁆ = ⟨0, 0, 0, 0, 0, 2⟩ := by
  ext <;> simp only [commutatorElement_def, ex5x1, ex5x2,
    ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z, ex5Shift, ex5Form] <;>
    decide

private lemma ex5_comm_x3_x0 : ⁅ex5x3, ex5x0⁆ = ⟨0, 0, 0, 0, 0, 3⟩ := by
  ext <;> simp only [commutatorElement_def, ex5x0, ex5x3,
    ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z, ex5Shift, ex5Form] <;>
    decide

private lemma ex5_zGen_pow (k : ℕ) : ex5zGen ^ k = ⟨0, 0, 0, 0, 0, k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    ext <;> simp [ex5zGen, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
      ex5Shift, ex5Form]

private lemma ex5_x3_pow (k : ℕ) : ex5x3 ^ k = ⟨0, 0, 0, 0, k, 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    ext <;> simp [ex5x3, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
      ex5Shift, ex5Form]

private lemma ex5_x2_pow (k : ℕ) : ex5x2 ^ k = ⟨0, 0, 0, k, 0, 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    ext <;> simp [ex5x2, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
      ex5Shift, ex5Form]

private lemma ex5_x1_pow (k : ℕ) : ex5x1 ^ k = ⟨0, 0, k, 0, 0, 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    ext <;> simp [ex5x1, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
      ex5Shift, ex5Form]

private lemma ex5_lcs_1 : lowerCentralSeries (⊤ : Subgroup Ex5) 1 = ex5L1 := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.commutator_le.mpr fun x _ y _ ↦ ex5_commutator_t_v0 x y
  · have h3 : ex5x3 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 1 := by
      rw [← ex5_comm_τ_x2]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hz2 : (⟨0, 0, 0, 0, 0, 2⟩ : Ex5) ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 1 := by
      rw [← ex5_comm_x0_x3]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hz1 : ex5zGen ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 1 := by
      have hpow : (⟨0, 0, 0, 0, 0, 2⟩ : Ex5) ^ 3 = ex5zGen := by
        rw [show (⟨0, 0, 0, 0, 0, 2⟩ : Ex5) = ex5zGen ^ 2 by rw [ex5_zGen_pow]; rfl,
          ← pow_mul, ex5_zGen_pow]
        ext <;> decide
      exact hpow ▸ Subgroup.pow_mem _ hz2 3
    have h2 : ex5x2 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 1 := by
      have hprod : (⟨0, 0, 0, 1, 3, 4⟩ : Ex5) * (ex5x3 ^ 3 * ex5zGen ^ 4)⁻¹ = ex5x2 := by
        rw [ex5_x3_pow, ex5_zGen_pow]
        ext <;> simp only [ex5x2, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3,
          ex5_mul_z, ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z,
          ex5Shift, ex5Form] <;> decide
      rw [← hprod, ← ex5_comm_τ_x1]
      exact Subgroup.mul_mem _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
        (Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ h3 3)
          (Subgroup.pow_mem _ hz1 4)))
    have h1 : ex5x1 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 1 := by
      have hprod : (⟨0, 0, 1, 3, 1, 1⟩ : Ex5) *
          (ex5x2 ^ 3 * ex5x3 * ex5zGen ^ 4)⁻¹ = ex5x1 := by
        rw [ex5_x2_pow, ex5_zGen_pow]
        ext <;> simp only [ex5x1, ex5x3, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2,
          ex5_mul_v3, ex5_mul_z, ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3,
          ex5_inv_z, ex5Shift, ex5Form] <;> decide
      rw [← hprod, ← ex5_comm_τ_x0]
      exact Subgroup.mul_mem _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
        (Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
          (Subgroup.pow_mem _ h2 3) h3) (Subgroup.pow_mem _ hz1 4)))
    intro g hg
    rcases hg with ⟨ht, hv0⟩
    have hfac : g = ex5x1 ^ g.v1.val * ex5x2 ^ g.v2.val * ex5x3 ^ g.v3.val *
        ex5zGen ^ (g.z + g.v1 * g.v2).val := by
      rw [ex5_x1_pow, ex5_x2_pow, ex5_x3_pow, ex5_zGen_pow]
      ext <;> simp [ht, hv0, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3,
        ex5_mul_z, ex5Shift, ex5Form]
    rw [hfac]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.pow_mem _ h1 _) (Subgroup.pow_mem _ h2 _)) (Subgroup.pow_mem _ h3 _))
      (Subgroup.pow_mem _ hz1 _)

private lemma ex5_lcs_2 : lowerCentralSeries (⊤ : Subgroup Ex5) 2 = ex5L2 := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.lowerCentralSeries_succ, ex5_lcs_1]
    exact Subgroup.commutator_le.mpr fun x hx y _ ↦ ex5_commutator_L1 hx
  · have hx1_in : ex5x1 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 1 := by
      rw [ex5_lcs_1]; exact ⟨rfl, rfl⟩
    have hx2_in : ex5x2 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 1 := by
      rw [ex5_lcs_1]; exact ⟨rfl, rfl⟩
    have h3 : ex5x3 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 2 := by
      rw [Subgroup.lowerCentralSeries_succ, ← ex5_comm_τ_x2]
      have : ⁅ex5x2, ex5τ⁆⁻¹ = ⁅ex5τ, ex5x2⁆ := commutatorElement_inv ex5x2 ex5τ
      rw [← this]
      exact Subgroup.inv_mem _
        (Subgroup.commutator_mem_commutator hx2_in (Subgroup.mem_top _))
    have hz3 : (⟨0, 0, 0, 0, 0, 3⟩ : Ex5) ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 2 := by
      rw [Subgroup.lowerCentralSeries_succ, ← ex5_comm_x1_x2]
      exact Subgroup.commutator_mem_commutator hx1_in (Subgroup.mem_top _)
    have hz1 : ex5zGen ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 2 := by
      have hpow : (⟨0, 0, 0, 0, 0, 3⟩ : Ex5) ^ 2 = ex5zGen := by
        rw [show (⟨0, 0, 0, 0, 0, 3⟩ : Ex5) = ex5zGen ^ 3 by rw [ex5_zGen_pow]; rfl,
          ← pow_mul, ex5_zGen_pow]
        ext <;> decide
      exact hpow ▸ Subgroup.pow_mem _ hz3 2
    have h2 : ex5x2 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 2 := by
      have hprod : (⟨0, 0, 0, 1, 3, 4⟩ : Ex5) * (ex5x3 ^ 3 * ex5zGen ^ 4)⁻¹ = ex5x2 := by
        rw [ex5_x3_pow, ex5_zGen_pow]
        ext <;> simp only [ex5x2, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3,
          ex5_mul_z, ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z,
          ex5Shift, ex5Form] <;> decide
      rw [← hprod, ← ex5_comm_τ_x1]
      have hcomm_in : ⁅ex5τ, ex5x1⁆ ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 2 := by
        rw [Subgroup.lowerCentralSeries_succ, ← commutatorElement_inv ex5x1 ex5τ]
        exact Subgroup.inv_mem _
          (Subgroup.commutator_mem_commutator hx1_in (Subgroup.mem_top _))
      exact Subgroup.mul_mem _ hcomm_in
        (Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ h3 3)
          (Subgroup.pow_mem _ hz1 4)))
    intro g hg
    rcases hg with ⟨ht, hv0, hv1⟩
    have hfac : g = ex5x2 ^ g.v2.val * ex5x3 ^ g.v3.val * ex5zGen ^ g.z.val := by
      rw [ex5_x2_pow, ex5_x3_pow, ex5_zGen_pow]
      ext <;> simp [ht, hv0, hv1, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3,
        ex5_mul_z, ex5Shift, ex5Form]
    rw [hfac]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.pow_mem _ h2 _) (Subgroup.pow_mem _ h3 _)) (Subgroup.pow_mem _ hz1 _)

private lemma ex5_lcs_3 : lowerCentralSeries (⊤ : Subgroup Ex5) 3 = ex5L3 := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.lowerCentralSeries_succ, ex5_lcs_2]
    exact Subgroup.commutator_le.mpr fun x hx y _ ↦ ex5_commutator_L2 hx
  · have hx2_in : ex5x2 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 2 := by
      rw [ex5_lcs_2]; exact ⟨rfl, rfl, rfl⟩
    have h3 : ex5x3 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 3 := by
      rw [Subgroup.lowerCentralSeries_succ, ← ex5_comm_τ_x2, ← commutatorElement_inv ex5x2 ex5τ]
      exact Subgroup.inv_mem _
        (Subgroup.commutator_mem_commutator hx2_in (Subgroup.mem_top _))
    have hz2 : (⟨0, 0, 0, 0, 0, 2⟩ : Ex5) ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 3 := by
      rw [Subgroup.lowerCentralSeries_succ, ← ex5_comm_x2_x1]
      exact Subgroup.commutator_mem_commutator hx2_in (Subgroup.mem_top _)
    have hz1 : ex5zGen ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 3 := by
      have hpow : (⟨0, 0, 0, 0, 0, 2⟩ : Ex5) ^ 3 = ex5zGen := by
        rw [show (⟨0, 0, 0, 0, 0, 2⟩ : Ex5) = ex5zGen ^ 2 by rw [ex5_zGen_pow]; rfl,
          ← pow_mul, ex5_zGen_pow]
        ext <;> decide
      exact hpow ▸ Subgroup.pow_mem _ hz2 3
    intro g hg
    rcases hg with ⟨ht, hv0, hv1, hv2⟩
    have hfac : g = ex5x3 ^ g.v3.val * ex5zGen ^ g.z.val := by
      rw [ex5_x3_pow, ex5_zGen_pow]
      ext <;> simp [ht, hv0, hv1, hv2, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3,
        ex5_mul_z, ex5Shift, ex5Form]
    rw [hfac]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ h3 _) (Subgroup.pow_mem _ hz1 _)

private lemma ex5_lcs_4 : lowerCentralSeries (⊤ : Subgroup Ex5) 4 = ex5L4 := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.lowerCentralSeries_succ, ex5_lcs_3]
    exact Subgroup.commutator_le.mpr fun x hx y _ ↦ ex5_commutator_L3 hx
  · have hx3_in : ex5x3 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 3 := by
      rw [ex5_lcs_3]; exact ⟨rfl, rfl, rfl, rfl⟩
    have hz3 : (⟨0, 0, 0, 0, 0, 3⟩ : Ex5) ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 4 := by
      rw [Subgroup.lowerCentralSeries_succ, ← ex5_comm_x3_x0]
      exact Subgroup.commutator_mem_commutator hx3_in (Subgroup.mem_top _)
    have hz1 : ex5zGen ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 4 := by
      have hpow : (⟨0, 0, 0, 0, 0, 3⟩ : Ex5) ^ 2 = ex5zGen := by
        rw [show (⟨0, 0, 0, 0, 0, 3⟩ : Ex5) = ex5zGen ^ 3 by rw [ex5_zGen_pow]; rfl,
          ← pow_mul, ex5_zGen_pow]
        ext <;> decide
      exact hpow ▸ Subgroup.pow_mem _ hz3 2
    intro g hg
    rcases hg with ⟨ht, hv0, hv1, hv2, hv3⟩
    have hfac : g = ex5zGen ^ g.z.val := by
      rw [ex5_zGen_pow]
      ext <;> simp [ht, hv0, hv1, hv2, hv3]
    rw [hfac]
    exact Subgroup.pow_mem _ hz1 _

private lemma ex5_lcs_5 : lowerCentralSeries (⊤ : Subgroup Ex5) 5 = ⊥ := by
  rw [Subgroup.lowerCentralSeries_succ, ex5_lcs_4, eq_bot_iff]
  exact Subgroup.commutator_le.mpr fun x hx y _ ↦ ex5_commutator_L4 hx

private lemma ex5_isExceptional : PaperLib.IsExceptionalMaximalClassPGroup 5 Ex5 := by
  have hnil : Group.IsNilpotent Ex5 :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨5, ex5_lcs_5⟩
  have hle : Group.nilpotencyClass Ex5 ≤ 5 :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp ex5_lcs_5
  have hnle : ¬ Group.nilpotencyClass Ex5 ≤ 4 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le, ex5_lcs_4]
    intro hbot
    have hz : ex5zGen ∈ (⊥ : Subgroup Ex5) := hbot ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hne : ex5zGen ≠ (1 : Ex5) := by
      intro h
      exact absurd (congrArg Ex5.z h) (by decide)
    exact hne (Subgroup.mem_bot.mp hz)
  have hcl : Group.nilpotencyClass Ex5 = 5 := by omega
  have hnot1 : ex5τ ∉ Group.twoStepCentralizer Ex5 1 := by
    intro hmem
    rw [Group.twoStepCentralizer_eq_centralizerMod, Subgroup.mem_centralizerMod_iff,
      ex5_lcs_1, ex5_lcs_3] at hmem
    have hcomm := hmem ex5x1 ⟨rfl, rfl⟩
    rw [ex5_comm_τ_x1] at hcomm
    exact absurd hcomm.2.2.2 (by decide)
  have hin3 : ex5τ ∈ Group.twoStepCentralizer Ex5 3 := by
    rw [Group.twoStepCentralizer_eq_centralizerMod, Subgroup.mem_centralizerMod_iff,
      ex5_lcs_3, ex5_lcs_5]
    intro h hh
    rcases hh with ⟨hht, hhv0, hhv1, hhv2⟩
    rw [Subgroup.mem_bot]
    ext
    · simp [commutatorElement_def, ex5_mul_t, ex5_inv_t, ex5_one_t]
    · simp [commutatorElement_def, ex5_mul_v0, ex5_inv_v0, ex5_one_v0]
    · simp [commutatorElement_def, ex5_mul_v1, ex5_mul_t,
        ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_one_v1, hht, hhv0, hhv1]
    · simp only [commutatorElement_def, ex5_mul_v2, ex5_mul_t,
        ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_one_v2, hht, hhv0, hhv1, hhv2]
      apply sub_eq_zero.mp
      calc
        _ = -(5 : ZMod 5) * (ex5τ.t ^ 2 * ex5τ.v0) := by ring
        _ = 0 := by rw [zmod5_five, neg_zero, zero_mul]
    · simp [commutatorElement_def, ex5τ, ex5_mul_v3, ex5_mul_t,
        ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_one_v3,
        hht, hhv0, hhv1, hhv2]
    · simp only [commutatorElement_def, ex5τ, ex5_mul_z, ex5_mul_t, ex5_mul_v0, ex5_mul_v1,
        ex5_mul_v2, ex5_mul_v3, ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3,
        ex5_inv_z, ex5_one_z, ex5Shift, ex5Form, hht, hhv0, hhv1, hhv2]
      ring
  refine ⟨by decide, 6, by omega, natCard_ex5, hcl, 1, 3, by omega, by omega, by omega, by omega,
    fun heq ↦ hnot1 (heq ▸ hin3)⟩

/-- Positive domain-authentic witness: there exists a finite $5$-group of order $5^6$ that is an
exceptional maximal-class $5$-group (having distinct two-step centralizers at $k = 1$ and
$k = 3$). -/
theorem exists_isExceptionalMaximalClassPGroup_five :
    ∃ (G : Type) (_ : Group G),
      PaperLib.IsExceptionalMaximalClassPGroup 5 G ∧ Nat.card G = 5 ^ 6 :=
  ⟨Ex5, inferInstance, ex5_isExceptional, natCard_ex5⟩

end ExceptionalWitness

end
