module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.SylowIntersection.Defs

import PaperLib.GroupTheory.SylowIntersection.SymmetricProb
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# The Mazurov–Zenkov Sylow Core-Intersection Property for Finite Simple Groups

Unconditional base cases, $p$-core triviality, hypothesis-sharpness witnesses, local
core-intersection consequences for finite nonabelian simple groups, and the canonical global
predicate for the Zenkov–Mazurov theorem (all proofs under standard Lean axioms):

1. **$p$-core triviality, base cases, and hypothesis-sharpness witnesses**:
   - Triviality of $O_p(G)$ for every prime $p$ in any finite nonabelian simple group $G$
     (`PaperLib.Subgroup.pCore_eq_bot_of_isNonabelianSimple`).
   - Arbitrary commutative groups (and hence abelian finite simple groups) unconditionally satisfy
     $(*)_p$ and $(*)$
     (`PaperLib.Group.hasSylowCoreIntersectionAt_of_isMulCommutative`,
     `PaperLib.Group.hasSylowCoreIntersection_of_isMulCommutative`,
     `PaperLib.Group.IsPrimeCyclicSimple.hasSylowCoreIntersection`).
   - Every Sylow subgroup of $A_5$ has order $1$, $3$, $4$, or $5$ and is hence abelian, so $A_5$
     unconditionally satisfies $(*)$ via Brodkey's theorem
     (`PaperLib.Sylow.isMulCommutative_alternatingGroup_fin_five`,
     `PaperLib.Group.hasSylowCoreIntersection_alternatingGroup_fin_five`).
   - For every $n \ge 5$, $A_n$ is a finite nonabelian simple group
     (`PaperLib.alternatingGroup.isNonabelianSimple_of_five_le`), and all sufficiently large
     alternating groups $A_n$ unconditionally satisfy $(*)$ via the uniform $O(1 / n)$ odd-prime
     and $\le 99 / 100$ $2$-Sylow conjugate-intersection bounds
     (`PaperLib.Group.exists_hasSylowCoreIntersection_alternatingGroup_of_large`).
   - Sharpness of simplicity on $\mathbb{F}_3^2 \rtimes D_8$ (`Group.F3SqSemidirectD8`, order
     $72$), which is finite and not simple
     (`PaperLib.Group.not_isSimpleGroup_f3SqSemidirectD8`) while failing $(*)_2$ and $(*)$
     (`Group.not_hasSylowCoreIntersection_f3SqSemidirectD8`).
2. **Mazurov–Zenkov predicate and local core-intersection consequences**:
   - `PaperLib.Group.MazurovZenkovProperty` (`PaperLib.Group.mazurovZenkovProperty_iff`)
     characterizing the Zenkov–Mazurov theorem for finite simple groups.
   - Local $(*)_p$ characterizations for finite nonabelian simple groups: trivial conjugate Sylow
     intersection $P \cap (x \cdot P) = \bot$ and `Sylow.goodElements` equality
     (`PaperLib.Sylow.exists_conj_inf_eq_bot_of_isNonabelianSimple_of_hasSylowCoreIntersectionAt`,
     `PaperLib.Sylow.goodElements_eq_of_isNonabelianSimple_of_hasSylowCoreIntersectionAt`),
     together with unconditional instantiations for $A_5$ and all sufficiently large $A_n$
     (`PaperLib.Sylow.exists_conj_inf_eq_bot_alternatingGroup_fin_five`,
     `PaperLib.Sylow.goodElements_eq_alternatingGroup_fin_five`,
     `PaperLib.Sylow.exists_conj_inf_eq_bot_and_goodElements_eq_alternatingGroup_of_large`).

## Main declarations

- `PaperLib.Subgroup.pCore_eq_bot_of_isNonabelianSimple`: $O_p(G) = \bot$ for every prime $p$ in
  a finite nonabelian simple group $G$.
- `PaperLib.Group.hasSylowCoreIntersectionAt_of_isMulCommutative`,
  `PaperLib.Group.hasSylowCoreIntersection_of_isMulCommutative`,
  `PaperLib.Group.IsPrimeCyclicSimple.hasSylowCoreIntersection`: commutative and prime-cyclic
  simple base cases for $(*)_p$ and $(*)$.
- `PaperLib.Sylow.isMulCommutative_alternatingGroup_fin_five`,
  `PaperLib.Group.hasSylowCoreIntersection_alternatingGroup_fin_five`: $A_5$ base case via
  Brodkey's theorem.
- `PaperLib.alternatingGroup.isNonabelianSimple_of_five_le`,
  `PaperLib.Group.exists_hasSylowCoreIntersection_alternatingGroup_of_large`: nonabelian simplicity
  of $A_n$ ($n \ge 5$) and asymptotic alternating family satisfying $(*)$.
- `PaperLib.Group.not_isSimpleGroup_f3SqSemidirectD8`: sharpness witness showing that dropping
  `[IsSimpleGroup G]` breaks $(*)$.
- `PaperLib.Group.MazurovZenkovProperty`, `PaperLib.Group.mazurovZenkovProperty_iff`: canonical
  `Prop` predicate and per-prime characterization for the Zenkov–Mazurov property on finite simple
  groups.
- `PaperLib.Sylow.exists_conj_inf_eq_bot_of_isNonabelianSimple_of_hasSylowCoreIntersectionAt`,
  `PaperLib.Sylow.goodElements_eq_of_isNonabelianSimple_of_hasSylowCoreIntersectionAt`: trivial
  conjugate Sylow intersection and good-elements characterization for finite nonabelian simple
  groups satisfying $(*)_p$.
- `PaperLib.Sylow.exists_conj_inf_eq_bot_alternatingGroup_fin_five`,
  `PaperLib.Sylow.goodElements_eq_alternatingGroup_fin_five`,
  `PaperLib.Sylow.exists_conj_inf_eq_bot_and_goodElements_eq_alternatingGroup_of_large`:
  unconditional applications to $A_5$ and large $A_n$.

## References

- V. I. Zenkov and V. D. Mazurov, *The intersection of Sylow subgroups in finite groups*,
  Algebra and Logic **35** (1996), 236–240, doi:10.1007/bf02367025.
- J. S. Brodkey, *A note on finite groups with an abelian Sylow group*, Proc. Amer. Math. Soc.
  **14** (1963), 132–133, doi:10.1090/s0002-9939-1963-0142631-x.
- D. Gorenstein, *Finite Simple Groups*, Springer, 1982, doi:10.1007/978-1-4684-8497-7.
* Francesca Lisi, Luca Sabatini, *Sylow subgroups for distinct primes and intersection of
  nilpotent subgroups*, arXiv:2505.21222 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace PaperLib

universe u

/-! ### 1. $p$-core triviality, base cases, and hypothesis-sharpness witnesses -/

section BaseCasesAndSharpness

/-- In any finite nonabelian simple group $G$, the $p$-core $O_p(G)$ is trivial for every prime
$p$. -/
theorem Subgroup.pCore_eq_bot_of_isNonabelianSimple {G : Type*} [Group G] [Finite G]
    [_root_.Group.IsNonabelianSimple G] {p : ℕ} (hp : p.Prime) :
    _root_.Subgroup.pCore p G = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  refine (_root_.Subgroup.instNormalPCore p).eq_bot_or_eq_top.resolve_right fun htop ↦ ?_
  have : _root_.Group.IsNilpotent G := (_root_.Subgroup.pCore_eq_top_iff.mp htop).isNilpotent
  exact _root_.Group.IsNonabelianSimple.not_isSolvable (T := G) inferInstance

/-- Every commutative group $G$ satisfies `Group.HasSylowCoreIntersectionAt p G` for every
$p \in \mathbb{N}$: every Sylow $p$-subgroup $P$ is normal in $G$, so $P \cap P = P = O_p(G)$. -/
theorem Group.hasSylowCoreIntersectionAt_of_isMulCommutative {G : Type*} [Group G]
    [IsMulCommutative G] (p : ℕ) : _root_.Group.HasSylowCoreIntersectionAt p G := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hnorm : (P : _root_.Subgroup G).Normal :=
    _root_.Subgroup.normal_of_isMulCommutative (P : _root_.Subgroup G)
  refine _root_.Group.hasSylowCoreIntersectionAt_iff _ _ |>.mpr ⟨P, P, ?_⟩
  rw [inf_idem, _root_.Subgroup.pCore_eq_normalCore_sylow P]
  exact le_antisymm (_root_.Subgroup.normal_le_normalCore.mpr le_rfl)
    (P : _root_.Subgroup G).normalCore_le

/-- Every commutative group $G$ (and in particular every finite abelian group) satisfies the Sylow
core-intersection property `Group.HasSylowCoreIntersection G`. -/
theorem Group.hasSylowCoreIntersection_of_isMulCommutative {G : Type*} [Group G]
    [IsMulCommutative G] : _root_.Group.HasSylowCoreIntersection G :=
  _root_.Group.hasSylowCoreIntersection_iff G |>.mpr fun p _ ↦
    Group.hasSylowCoreIntersectionAt_of_isMulCommutative p

/-- Every prime-order cyclic simple group (i.e., every abelian finite simple group) satisfies
`Group.HasSylowCoreIntersection` under standard Lean axioms. -/
theorem Group.IsPrimeCyclicSimple.hasSylowCoreIntersection {G : Type*} [Group G]
    (hG : _root_.Group.IsPrimeCyclicSimple G) : _root_.Group.HasSylowCoreIntersection G :=
  have := hG.isMulCommutative
  Group.hasSylowCoreIntersection_of_isMulCommutative

/-- Every Sylow $p$-subgroup of $A_5 = \mathrm{alternatingGroup}(\mathrm{Fin}\,5)$ (at any prime
$p$) has order $1$, $3$, $4$, or $5$ and is therefore commutative. -/
theorem Sylow.isMulCommutative_alternatingGroup_fin_five {p : ℕ} (hp : p.Prime)
    (P : Sylow p (_root_.alternatingGroup (Fin 5))) : IsMulCommutative P := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard60 : Nat.card (_root_.alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  have hcardP : Nat.card P = p ^ (60 : ℕ).factorization p := by
    rw [P.card_eq_multiplicity, hcard60]
  by_cases hp2 : p = 2
  · subst hp2
    have hfac2 : (60 : ℕ).factorization 2 = 2 := by
      rw [show (60 : ℕ) = 2 ^ 2 * 15 from by decide,
        Nat.factorization_mul (by decide) (by decide), add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 15), add_zero]
    exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [hcardP, hfac2])
  · have hfac_le : (60 : ℕ).factorization p ≤ 1 := by
      by_contra hlt
      have hdvd : p ^ 2 ∣ 60 :=
        (Nat.pow_dvd_pow p (by omega : 2 ≤ (60 : ℕ).factorization p)).trans
          (Nat.ordProj_dvd 60 p)
      have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
      have hp_le7 : p ≤ 7 := by
        by_contra hp8
        have h64 : 64 ≤ p ^ 2 := by nlinarith
        have hle60 : p ^ 2 ≤ 60 := Nat.le_of_dvd (by decide) hdvd
        omega
      interval_cases p <;> exact absurd hdvd (by decide)
    have hdvd_p : Nat.card P ∣ p := by
      rw [hcardP]
      exact (Nat.pow_dvd_pow p hfac_le).trans (pow_one p).dvd
    have : IsCyclic P := isCyclic_of_card_dvd_prime hdvd_p
    exact IsCyclic.isMulCommutative

/-- Unconditional $A_5$ base case (under standard Lean axioms): the alternating group $A_5$ of
order $60 = 2^2 \cdot 3 \cdot 5$ satisfies
`Group.HasSylowCoreIntersection (alternatingGroup (Fin 5))` via Brodkey's theorem, since every
Sylow subgroup of $A_5$ is abelian. -/
theorem Group.hasSylowCoreIntersection_alternatingGroup_fin_five :
    _root_.Group.HasSylowCoreIntersection (_root_.alternatingGroup (Fin 5)) :=
  _root_.Group.hasSylowCoreIntersection_iff _ |>.mpr fun p hp ↦ by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p (_root_.alternatingGroup (Fin 5))) := inferInstance
    have : IsMulCommutative P := Sylow.isMulCommutative_alternatingGroup_fin_five hp P
    exact _root_.Group.hasSylowCoreIntersectionAt_of_isMulCommutative_sylow hp P

/-- For every $n \ge 5$, the alternating group $A_n = \mathrm{alternatingGroup}(\mathrm{Fin}\,n)$
is a nonabelian simple group. -/
theorem alternatingGroup.isNonabelianSimple_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    _root_.Group.IsNonabelianSimple (_root_.alternatingGroup (Fin n)) := by
  have : IsSimpleGroup (_root_.alternatingGroup (Fin n)) :=
    _root_.alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; exact hn)
  refine _root_.Group.isNonabelianSimple_iff.mpr ⟨inferInstance, fun hc ↦ ?_⟩
  have hle := _root_.alternatingGroup.isMulCommutative_iff_card_le_three.mp hc
  rw [Nat.card_fin] at hle
  omega

/-- Asymptotic alternating family (under standard Lean axioms): for all sufficiently large $n$,
the alternating group $A_n$ satisfies `Group.HasSylowCoreIntersection (alternatingGroup (Fin n))`.
-/
theorem Group.exists_hasSylowCoreIntersection_alternatingGroup_of_large :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      _root_.Group.HasSylowCoreIntersection (_root_.alternatingGroup (Fin n)) := by
  obtain ⟨N₂, hN₂⟩ := _root_.alternatingGroup.exists_sylow_two_conjInter_ne_bot_prob_le
  refine ⟨max N₂ 1801, fun n hn ↦ _root_.Group.hasSylowCoreIntersection_iff _ |>.mpr fun p hp ↦ ?_⟩
  have hnN₂ : N₂ ≤ n := (le_max_left N₂ 1801).trans hn
  have hn1801 : 1801 ≤ n := (le_max_right N₂ 1801).trans hn
  have : Fact p.Prime := ⟨hp⟩
  have : _root_.Group.IsNonabelianSimple (_root_.alternatingGroup (Fin n)) :=
    alternatingGroup.isNonabelianSimple_of_five_le (by omega)
  obtain ⟨P⟩ : Nonempty (Sylow p (_root_.alternatingGroup (Fin n))) := inferInstance
  have hprob_lt :
      (Nat.card {g : _root_.alternatingGroup (Fin n) |
          (P : _root_.Subgroup (_root_.alternatingGroup (Fin n))) ⊓
            ((g • P : Sylow p (_root_.alternatingGroup (Fin n))) :
              _root_.Subgroup (_root_.alternatingGroup (Fin n))) ≠ ⊥} : ℝ) /
        (Nat.card (_root_.alternatingGroup (Fin n)) : ℝ) < 1 := by
    by_cases hp2 : p = 2
    · subst hp2
      exact (hN₂ n hnN₂ P).trans_lt (by norm_num)
    · refine (_root_.alternatingGroup.sylow_conjInter_ne_bot_prob_le_of_odd_prime
        (by omega) hp2 P).trans_lt ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [div_lt_one hn_pos]
      exact_mod_cast (by omega : 1800 < n)
  have hex : ∃ g : _root_.alternatingGroup (Fin n),
      (P : _root_.Subgroup (_root_.alternatingGroup (Fin n))) ⊓
        ((g • P : Sylow p (_root_.alternatingGroup (Fin n))) :
          _root_.Subgroup (_root_.alternatingGroup (Fin n))) = ⊥ := by
    by_contra hall
    push Not at hall
    have hcard_eq :
        Nat.card {g : _root_.alternatingGroup (Fin n) |
          (P : _root_.Subgroup (_root_.alternatingGroup (Fin n))) ⊓
            ((g • P : Sylow p (_root_.alternatingGroup (Fin n))) :
              _root_.Subgroup (_root_.alternatingGroup (Fin n))) ≠ ⊥} =
          Nat.card (_root_.alternatingGroup (Fin n)) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv hall)
    have hcard_ne : (Nat.card (_root_.alternatingGroup (Fin n)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.card_pos (α := _root_.alternatingGroup (Fin n))).ne'
    rw [hcard_eq, div_self hcard_ne] at hprob_lt
    exact lt_irrefl (1 : ℝ) hprob_lt
  obtain ⟨g, hg⟩ := hex
  exact _root_.Group.hasSylowCoreIntersectionAt_iff _ _ |>.mpr
    ⟨P, g • P, hg.trans (Subgroup.pCore_eq_bot_of_isNonabelianSimple hp).symm⟩

/-- Hypothesis-sharpness counterexample (under standard Lean axioms): the semidirect product
$\mathbb{F}_3^2 \rtimes D_8$ (`Group.F3SqSemidirectD8`, order $72$) is not a simple group, since
its normal subgroup $\mathbb{F}_3^2$ is neither $\bot$ nor $\top$, while
`Group.not_hasSylowCoreIntersection_f3SqSemidirectD8` shows it fails $(*)_2$ and $(*)$. -/
theorem Group.not_isSimpleGroup_f3SqSemidirectD8 :
    ¬ IsSimpleGroup _root_.Group.F3SqSemidirectD8 :=
  fun hsimp ↦ by
  let N : _root_.Subgroup _root_.Group.F3SqSemidirectD8 :=
    (SemidirectProduct.rightHom : _root_.Group.F3SqSemidirectD8 →* DihedralGroup 4).ker
  rcases (@_root_.Subgroup.Normal.eq_bot_or_eq_top _ _ hsimp N inferInstance) with hbot | htop
  · let v : Multiplicative (Fin 2 → ZMod 3) := Multiplicative.ofAdd (fun _ ↦ 1)
    have hvN : SemidirectProduct.inl v ∈ N := SemidirectProduct.rightHom_inl v
    rw [hbot, _root_.Subgroup.mem_bot] at hvN
    have hv1 : v = 1 := SemidirectProduct.inl_injective (hvN.trans (map_one _).symm)
    have h10 : (1 : ZMod 3) = 0 := congrFun (congrArg Multiplicative.toAdd hv1) 0
    exact absurd h10 (by decide)
  · have hrN : SemidirectProduct.inr (DihedralGroup.r 1) ∈ N :=
      htop ▸ _root_.Subgroup.mem_top _
    have hr1 : DihedralGroup.r 1 = (1 : DihedralGroup 4) := by
      simpa [N, MonoidHom.mem_ker] using hrN
    exact absurd hr1 (by decide)

end BaseCasesAndSharpness

/-! ### 2. Mazurov–Zenkov property predicate and local core-intersection consequences -/

section MazurovZenkovAndLocalConsequences

/-- **Mazurov–Zenkov Property** (Zenkov–Mazurov, 1996, *Algebra and Logic* 35, 236–240):
every finite simple group satisfies the Sylow core-intersection property $(*)$, i.e., for every
prime $p$ there exist Sylow $p$-subgroups intersecting in $O_p(G)$. -/
def Group.MazurovZenkovProperty : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G], _root_.Group.HasSylowCoreIntersection G

/-- Characterization of `PaperLib.Group.MazurovZenkovProperty` in terms of per-prime Sylow core
intersections. -/
theorem Group.mazurovZenkovProperty_iff :
    Group.MazurovZenkovProperty.{u} ↔
      ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G] {p : ℕ} (_hp : p.Prime),
        _root_.Group.HasSylowCoreIntersectionAt p G := by
  refine ⟨fun h G _ _ _ p hp ↦ (_root_.Group.hasSylowCoreIntersection_iff G).mp (h G) p hp, ?_⟩
  exact fun h G _ _ _ _ hp ↦ h G hp

/-- In any finite nonabelian simple group $G$ satisfying $(*)_p$ at a prime $p$, for every Sylow
$p$-subgroup $P \in \mathrm{Syl}_p(G)$ there exists $x \in G$ such that
$P \cap (x \cdot P) = \bot$. -/
theorem Sylow.exists_conj_inf_eq_bot_of_isNonabelianSimple_of_hasSylowCoreIntersectionAt
    {G : Type*} [Group G] [Finite G] [_root_.Group.IsNonabelianSimple G]
    {p : ℕ} (hp : p.Prime) (h : _root_.Group.HasSylowCoreIntersectionAt p G) (P : Sylow p G) :
    ∃ x : G, (P : _root_.Subgroup G) ⊓ ((x • P : Sylow p G) : _root_.Subgroup G) = ⊥ := by
  simpa [Subgroup.pCore_eq_bot_of_isNonabelianSimple hp] using
    (_root_.Group.hasSylowCoreIntersectionAt_iff_forall_sylow hp).mp h P

/-- In any finite nonabelian simple group $G$ satisfying $(*)_p$ at a prime $p$, for every
$P \in \mathrm{Syl}_p(G)$ the set of good elements is
$\Gamma_G(P) = \{x \in G \mid P \cap (x \cdot P) = \bot\}$. -/
theorem Sylow.goodElements_eq_of_isNonabelianSimple_of_hasSylowCoreIntersectionAt
    {G : Type*} [Group G] [Finite G] [_root_.Group.IsNonabelianSimple G]
    {p : ℕ} (hp : p.Prime) (h : _root_.Group.HasSylowCoreIntersectionAt p G) (P : Sylow p G) :
    P.goodElements =
      {x : G | (P : _root_.Subgroup G) ⊓ ((x • P : Sylow p G) : _root_.Subgroup G) = ⊥} := by
  rw [_root_.Sylow.goodElements_eq_of_hasSylowCoreIntersectionAt hp h P,
    Subgroup.pCore_eq_bot_of_isNonabelianSimple hp]

/-- Unconditional $A_5$ conjugate-triviality (under standard Lean axioms): for every prime $p$ and
every $P \in \mathrm{Syl}_p(A_5)$, there exists $x \in A_5$ with $P \cap (x \cdot P) = \bot$. -/
theorem Sylow.exists_conj_inf_eq_bot_alternatingGroup_fin_five {p : ℕ} (hp : p.Prime)
    (P : Sylow p (_root_.alternatingGroup (Fin 5))) :
    ∃ x : _root_.alternatingGroup (Fin 5),
      (P : _root_.Subgroup (_root_.alternatingGroup (Fin 5))) ⊓
        ((x • P : Sylow p (_root_.alternatingGroup (Fin 5))) :
          _root_.Subgroup (_root_.alternatingGroup (Fin 5))) = ⊥ :=
  have : _root_.Group.IsNonabelianSimple (_root_.alternatingGroup (Fin 5)) :=
    alternatingGroup.isNonabelianSimple_of_five_le (by decide)
  Sylow.exists_conj_inf_eq_bot_of_isNonabelianSimple_of_hasSylowCoreIntersectionAt hp
    (Group.hasSylowCoreIntersection_alternatingGroup_fin_five p hp) P

/-- Unconditional $A_5$ good-elements characterization (under standard Lean axioms): for every
prime $p$ and every $P \in \mathrm{Syl}_p(A_5)$,
$\Gamma_{A_5}(P) = \{x \in A_5 \mid P \cap (x \cdot P) = \bot\}$. -/
theorem Sylow.goodElements_eq_alternatingGroup_fin_five {p : ℕ} (hp : p.Prime)
    (P : Sylow p (_root_.alternatingGroup (Fin 5))) :
    P.goodElements = {x : _root_.alternatingGroup (Fin 5) |
      (P : _root_.Subgroup (_root_.alternatingGroup (Fin 5))) ⊓
        ((x • P : Sylow p (_root_.alternatingGroup (Fin 5))) :
          _root_.Subgroup (_root_.alternatingGroup (Fin 5))) = ⊥} :=
  have : _root_.Group.IsNonabelianSimple (_root_.alternatingGroup (Fin 5)) :=
    alternatingGroup.isNonabelianSimple_of_five_le (by decide)
  Sylow.goodElements_eq_of_isNonabelianSimple_of_hasSylowCoreIntersectionAt hp
    (Group.hasSylowCoreIntersection_alternatingGroup_fin_five p hp) P

/-- Asymptotic alternating family (under standard Lean axioms): for all sufficiently large $n$,
for every prime $p$ and every $P \in \mathrm{Syl}_p(A_n)$, there exists $x \in A_n$ such that
$P \cap (x \cdot P) = \bot$, and
$\Gamma_{A_n}(P) = \{x \in A_n \mid P \cap (x \cdot P) = \bot\}$. -/
theorem Sylow.exists_conj_inf_eq_bot_and_goodElements_eq_alternatingGroup_of_large :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {p : ℕ}, p.Prime →
      ∀ P : Sylow p (_root_.alternatingGroup (Fin n)),
        (∃ x : _root_.alternatingGroup (Fin n),
          (P : _root_.Subgroup (_root_.alternatingGroup (Fin n))) ⊓
            ((x • P : Sylow p (_root_.alternatingGroup (Fin n))) :
              _root_.Subgroup (_root_.alternatingGroup (Fin n))) = ⊥) ∧
        P.goodElements = {x : _root_.alternatingGroup (Fin n) |
          (P : _root_.Subgroup (_root_.alternatingGroup (Fin n))) ⊓
            ((x • P : Sylow p (_root_.alternatingGroup (Fin n))) :
              _root_.Subgroup (_root_.alternatingGroup (Fin n))) = ⊥} := by
  obtain ⟨N₀, hN₀⟩ := Group.exists_hasSylowCoreIntersection_alternatingGroup_of_large
  refine ⟨max N₀ 5, fun n hn p hp P ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ 5).trans hn
  have hn5 : 5 ≤ n := (le_max_right N₀ 5).trans hn
  have : _root_.Group.IsNonabelianSimple (_root_.alternatingGroup (Fin n)) :=
    alternatingGroup.isNonabelianSimple_of_five_le hn5
  exact ⟨Sylow.exists_conj_inf_eq_bot_of_isNonabelianSimple_of_hasSylowCoreIntersectionAt hp
      (hN₀ n hnN₀ p hp) P,
    Sylow.goodElements_eq_of_isNonabelianSimple_of_hasSylowCoreIntersectionAt hp
      (hN₀ n hnN₀ p hp) P⟩

end MazurovZenkovAndLocalConsequences

end PaperLib
