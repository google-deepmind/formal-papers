module

public import PaperLib.GroupTheory.Growth.Basic
public import Mathlib.GroupTheory.Torsion

/-!
# Cayley Word-Ball Growth Regimes, Generator Invariance, and Free Burnside Groups

Subset-level Cayley word-ball geometry (`Group.IsFiniteSymmGenSet`, `Group.cayleyBall`,
`Group.cayleyGrowth`, `Group.cayleyWordLength`, `Group.cayleyWordDist`,
`Group.IsFiniteSymmGenSet.wordMetricSpace`), subset-level growth regimes
(`Group.HasPolynomialGrowthSet`, `Group.HasWeaklyPolynomialGrowthSet`,
`Group.polynomialGrowthDegree`, `Group.HasSuperpolynomialGrowthSet`, `Group.cayleyGrowthRate`,
`Group.HasSubexponentialGrowthSet`, `Group.HasExponentialGrowthSet`), generator invariance and
bridges to `Group.wordBall`, `Group.wordGrowth`, `Group.growthRate`, `Group.HasPolynomialGrowth`,
`Group.HasSubexponentialGrowth`, and `Group.HasExponentialGrowth`, and bounded-exponent / free
Burnside group foundations (`Group.HasExponentDividing`, `FreeBurnsideGroup`).

## Main declarations

* `Group.IsFiniteSymmGenSet`, `Group.exists_isFiniteSymmGenSet`, `Group.cayleyBall`,
  `Group.cayleyGrowth`, `Group.cayleyBall_coe_eq`, `Group.cayleyGrowth_coe_eq`,
  `Group.cayleyWordLength`, `Group.cayleyWordDist`, `Group.IsFiniteSymmGenSet.wordMetricSpace`.
* `Group.HasPolynomialGrowthSet`, `Group.HasWeaklyPolynomialGrowthSet`,
  `Group.polynomialGrowthDegree`, `Group.HasSuperpolynomialGrowthSet`, `Group.cayleyGrowthRate`,
  `Group.HasSubexponentialGrowthSet`, `Group.HasExponentialGrowthSet`, `Group.intSymmGenSet`,
  `Group.freeGroupFin2SymmGenSet`.
* `Group.exists_cayleyBall_subset_mul_of_isFiniteSymmGenSet`,
  `Group.hasPolynomialGrowthSet_iff_of_isFiniteSymmGenSet`,
  `Group.hasWeaklyPolynomialGrowthSet_iff_of_isFiniteSymmGenSet`,
  `Group.hasSuperpolynomialGrowthSet_iff_of_isFiniteSymmGenSet`,
  `Group.polynomialGrowthDegree_eq_of_isFiniteSymmGenSet`,
  `Group.IsFiniteSymmGenSet.hasPolynomialGrowthSet_iff_hasPolynomialGrowth`.
* `Group.isMulTorsion_iff_forall_exists_pow_eq_one`, `Group.HasExponentDividing`,
  `Group.hasExponentDividing_iff_exponent_dvd`, `FreeBurnsideGroup`, `FreeBurnsideGroup.mk`,
  `FreeBurnsideGroup.of`, `FreeBurnsideGroup.lift`, `FreeBurnsideGroup.homEquiv`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Pointwise Topology

namespace Group

/-! ### Finite Symmetric Generating Sets Containing the Identity -/

section IsFiniteSymmGenSetBasic
variable {G : Type*} [Group G]

/-- A subset $S \subseteq G$ is a finite symmetric generating set containing $1$ if $S$ is finite,
$1 \in S$, $S^{-1} = S$, and $\langle S \rangle = G$. -/
def IsFiniteSymmGenSet (S : Set G) : Prop :=
  S.Finite ∧ (1 : G) ∈ S ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤

/-- Unfolding identity for `Group.IsFiniteSymmGenSet`. -/
theorem isFiniteSymmGenSet_def (S : Set G) :
    IsFiniteSymmGenSet S = (S.Finite ∧ (1 : G) ∈ S ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤) := rfl

/-- Characterization of `Group.IsFiniteSymmGenSet`. -/
@[simp, grind =] theorem isFiniteSymmGenSet_iff {S : Set G} :
    IsFiniteSymmGenSet S ↔ S.Finite ∧ (1 : G) ∈ S ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤ := Iff.rfl

/-- A finite symmetric generating set is finite. -/
theorem IsFiniteSymmGenSet.finite {S : Set G} (hS : IsFiniteSymmGenSet S) : S.Finite := hS.1

/-- A finite symmetric generating set contains $1$. -/
theorem IsFiniteSymmGenSet.one_mem {S : Set G} (hS : IsFiniteSymmGenSet S) : (1 : G) ∈ S := hS.2.1

/-- A finite symmetric generating set satisfies $S^{-1} = S$. -/
theorem IsFiniteSymmGenSet.inv_eq_self {S : Set G} (hS : IsFiniteSymmGenSet S) : S⁻¹ = S := hS.2.2.1

/-- A finite symmetric generating set satisfies $\langle S \rangle = \top$. -/
theorem IsFiniteSymmGenSet.closure_eq_top {S : Set G} (hS : IsFiniteSymmGenSet S) :
    Subgroup.closure S = ⊤ := hS.2.2.2

private lemma symmUnit_eq_of_one_mem_of_inv_eq {S : Set G} (h1 : (1 : G) ∈ S) (hinv : S⁻¹ = S) :
    symmUnit S = S := by
  rw [symmUnit_def, hinv, Set.union_self, Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr h1)]

/-- Every `Group.IsFiniteSymmGenSet` generates $G$ as a monoid (`Submonoid.closure S = ⊤`). -/
theorem IsFiniteSymmGenSet.submonoid_closure_eq_top {S : Set G} (hS : IsFiniteSymmGenSet S) :
    Submonoid.closure S = ⊤ := by
  have htop : (Subgroup.closure S).toSubmonoid = ⊤ := by rw [hS.closure_eq_top]; rfl
  rwa [Subgroup.closure_toSubmonoid, hS.inv_eq_self, Set.union_self] at htop

/-- Every group admitting a finite symmetric generating set is finitely generated (`Group.FG`). -/
theorem IsFiniteSymmGenSet.fg {S : Set G} (hS : IsFiniteSymmGenSet S) : Group.FG G := by
  classical
  exact Group.fg_iff'.mpr ⟨hS.finite.toFinset.card, hS.finite.toFinset, rfl,
    by simpa using hS.closure_eq_top⟩

/-- For finite $A \subseteq G$ with $\langle A \rangle = \top$, `symmUnit A` satisfies
`IsFiniteSymmGenSet`. -/
theorem isFiniteSymmGenSet_symmUnit {A : Set G} (hfin : A.Finite) (hcl : Subgroup.closure A = ⊤) :
    IsFiniteSymmGenSet (symmUnit A) :=
  ⟨by rw [symmUnit_def]; exact (hfin.union hfin.inv).union (Set.finite_singleton 1),
    one_mem_symmUnit A, inv_symmUnit A, by rw [closure_symmUnit_eq_closure, hcl]⟩
end IsFiniteSymmGenSetBasic

/-- Every finitely generated group admits a finite symmetric generating set containing $1$. -/
theorem exists_isFiniteSymmGenSet (G : Type*) [Group G] [hFG : Group.FG G] :
    ∃ S : Set G, IsFiniteSymmGenSet S := by
  obtain ⟨_, S₀, -, hS₀⟩ := Group.fg_iff'.mp hFG
  exact ⟨symmUnit (S₀ : Set G), isFiniteSymmGenSet_symmUnit S₀.finite_toSet hS₀⟩

/-! ### Cayley Balls, Cayley Volume Growth, and Word Metrics -/

section CayleyBallsAndMetrics
variable {G : Type*} [Group G]

/-- Closed Cayley ball $B_S(n) = S^n \subseteq G$ of radius $n \in \mathbb{N}$. -/
def cayleyBall (S : Set G) (n : ℕ) : Set G := S ^ n

/-- Unfolding identity for `Group.cayleyBall`. -/
theorem cayleyBall_def (S : Set G) (n : ℕ) : cayleyBall S n = S ^ n := rfl

/-- The radius-$0$ Cayley ball is `{1}`. -/
@[simp, grind =] theorem cayleyBall_zero (S : Set G) : cayleyBall S 0 = {1} := pow_zero S

/-- The radius-$1$ Cayley ball is `S`. -/
@[simp, grind =] theorem cayleyBall_one (S : Set G) : cayleyBall S 1 = S := pow_one S

/-- Step identity $B_S(n + 1) = B_S(n) \cdot S$. -/
theorem cayleyBall_succ (S : Set G) (n : ℕ) : cayleyBall S (n + 1) = cayleyBall S n * S :=
  pow_succ S n

/-- Multiplicativity $B_S(m + n) = B_S(m) \cdot B_S(n)$ of Cayley balls. -/
theorem cayleyBall_add (S : Set G) (m n : ℕ) :
    cayleyBall S (m + n) = cayleyBall S m * cayleyBall S n := pow_add S m n

/-- If $1 \in S$, then $1 \in B_S(n)$ for every $n \in \mathbb{N}$. -/
theorem one_mem_cayleyBall {S : Set G} (h1 : (1 : G) ∈ S) (n : ℕ) : (1 : G) ∈ cayleyBall S n :=
  Set.one_mem_pow h1

/-- Monotonicity of Cayley balls in the radius when $1 \in S$. -/
theorem cayleyBall_mono {S : Set G} (h1 : (1 : G) ∈ S) {m n : ℕ} (hmn : m ≤ n) :
    cayleyBall S m ⊆ cayleyBall S n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  intro g hg; rw [cayleyBall_add]; exact ⟨g, hg, 1, one_mem_cayleyBall h1 k, mul_one g⟩

/-- Every Cayley ball $B_S(n)$ of a finite subset $S \subseteq G$ is finite. -/
theorem finite_cayleyBall {S : Set G} (hfin : S.Finite) (n : ℕ) : (cayleyBall S n).Finite := by
  induction n with
  | zero => rw [cayleyBall_zero]; exact Set.finite_singleton 1
  | succ n ih => rw [cayleyBall_succ]; exact ih.mul hfin

/-- For $S : \mathrm{Finset}\ G$ with $1 \in S$ and $(S : \mathrm{Set}\ G)^{-1} = S$,
`cayleyBall (S : Set G) n = (wordBall S n : Set G)`. -/
theorem cayleyBall_coe_eq [DecidableEq G] (S : Finset G) (h1 : (1 : G) ∈ S)
    (hinv : (S : Set G)⁻¹ = (S : Set G)) (n : ℕ) :
    cayleyBall (S : Set G) n = (wordBall S n : Set G) := by
  rw [cayleyBall_def, coe_wordBall, symmUnit_eq_of_one_mem_of_inv_eq (Finset.mem_coe.mpr h1) hinv]

/-- Cayley volume growth function $\gamma_{G, S}(n) = |S^n| \in \mathbb{N}$ of $(G, S)$. -/
noncomputable def cayleyGrowth (S : Set G) (n : ℕ) : ℕ := (S ^ n).ncard

/-- Unfolding identity for `Group.cayleyGrowth`. -/
theorem cayleyGrowth_def (S : Set G) (n : ℕ) : cayleyGrowth S n = (S ^ n).ncard := rfl

/-- The radius-$0$ Cayley growth equals `1`. -/
@[simp, grind =] theorem cayleyGrowth_zero (S : Set G) : cayleyGrowth S 0 = 1 := by
  rw [cayleyGrowth_def, pow_zero]; exact Set.ncard_singleton 1

/-- The radius-$1$ Cayley growth equals `S.ncard`. -/
@[simp, grind =] theorem cayleyGrowth_one (S : Set G) : cayleyGrowth S 1 = S.ncard := by
  rw [cayleyGrowth_def, pow_one]

/-- For finite $S \subseteq G$ with $1 \in S$, $1 \le \gamma_{G, S}(n)$ for all $n$. -/
theorem one_le_cayleyGrowth {S : Set G} (hfin : S.Finite) (h1 : (1 : G) ∈ S) (n : ℕ) :
    1 ≤ cayleyGrowth S n :=
  (Set.ncard_pos (finite_cayleyBall hfin n)).mpr ⟨1, one_mem_cayleyBall h1 n⟩

/-- Monotonicity of `Group.cayleyGrowth` when $S$ is finite and $1 \in S$. -/
theorem cayleyGrowth_mono {S : Set G} (hfin : S.Finite) (h1 : (1 : G) ∈ S) {m n : ℕ}
    (hmn : m ≤ n) : cayleyGrowth S m ≤ cayleyGrowth S n :=
  Set.ncard_le_ncard (cayleyBall_mono h1 hmn) (finite_cayleyBall hfin n)

/-- Submultiplicativity $\gamma_{G, S}(m + n) \le \gamma_{G, S}(m)\,\gamma_{G, S}(n)$ for finite
$S \subseteq G$. -/
theorem cayleyGrowth_add_le {S : Set G} (hfin : S.Finite) (m n : ℕ) :
    cayleyGrowth S (m + n) ≤ cayleyGrowth S m * cayleyGrowth S n := by
  classical
  let F : Finset G := hfin.toFinset; have hF : (F : Set G) = S := hfin.coe_toFinset
  have hpow : ∀ k, cayleyGrowth S k = (F ^ k).card := fun k ↦ by
    rw [cayleyGrowth_def, ← hF, ← Finset.coe_pow, Set.ncard_coe_finset]
  rw [hpow (m + n), hpow m, hpow n, pow_add]; exact Finset.card_mul_le

/-- For finite $S \subseteq G$, `n ↦ (cayleyGrowth S n : ℝ)` is `Submultiplicative`. -/
theorem submultiplicative_cayleyGrowth {S : Set G} (hfin : S.Finite) :
    Submultiplicative (fun n : ℕ ↦ (cayleyGrowth S n : ℝ)) := fun m n ↦ by
  dsimp only; exact_mod_cast cayleyGrowth_add_le hfin m n

/-- For $S : \mathrm{Finset}\ G$ with $1 \in S$ and $(S : \mathrm{Set}\ G)^{-1} = S$,
`cayleyGrowth (S : Set G) n = wordGrowth S n`. -/
theorem cayleyGrowth_coe_eq (S : Finset G) (h1 : (1 : G) ∈ S)
    (hinv : (S : Set G)⁻¹ = (S : Set G)) (n : ℕ) :
    cayleyGrowth (S : Set G) n = wordGrowth S n := by
  rw [cayleyGrowth_def, wordGrowth_def, Nat.card_coe_set_eq,
    symmUnit_eq_of_one_mem_of_inv_eq (Finset.mem_coe.mpr h1) hinv]

/-- Cayley word length $\ell_S(g) = \inf\{n \in \mathbb{N} : g \in B_S(n)\}$. -/
noncomputable def cayleyWordLength (S : Set G) (g : G) : ℕ := sInf {n : ℕ | g ∈ cayleyBall S n}

/-- Unfolding identity for `Group.cayleyWordLength`. -/
theorem cayleyWordLength_def (S : Set G) (g : G) :
    cayleyWordLength S g = sInf {n : ℕ | g ∈ cayleyBall S n} := rfl

/-- `Group.cayleyWordLength` agrees unconditionally with `Monoid.setWordLength`. -/
theorem cayleyWordLength_eq_setWordLength (S : Set G) (g : G) :
    cayleyWordLength S g = Monoid.setWordLength S g := by
  rw [cayleyWordLength_def, Monoid.setWordLength_def]; congr 1; ext n
  simpa only [Set.mem_ofPred_eq, cayleyBall_def] using Monoid.mem_pow_iff_exists_isWordOver

/-- When $1 \in S$ and $S^{-1} = S$, `cayleyWordLength S` coincides with `wordLength S`. -/
theorem cayleyWordLength_eq_wordLength {S : Set G} (h1 : (1 : G) ∈ S) (hinv : S⁻¹ = S) (g : G) :
    cayleyWordLength S g = wordLength S g := by
  rw [wordLength_def, symmUnit_eq_of_one_mem_of_inv_eq h1 hinv, cayleyWordLength_eq_setWordLength]

/-- The identity element has Cayley word length `0`. -/
@[simp, grind =] theorem cayleyWordLength_one (S : Set G) : cayleyWordLength S (1 : G) = 0 := by
  rw [cayleyWordLength_eq_setWordLength, Monoid.setWordLength_one]

/-- If $g \in B_S(n)$, then $\ell_S(g) \le n$. -/
theorem cayleyWordLength_le_of_mem {S : Set G} {g : G} {n : ℕ} (hg : g ∈ cayleyBall S n) :
    cayleyWordLength S g ≤ n := Nat.sInf_le hg

/-- Every $g \in G$ lies in some Cayley ball $B_S(n)$ when `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.exists_mem_cayleyBall {S : Set G} (hS : IsFiniteSymmGenSet S) (g : G) :
    ∃ n : ℕ, g ∈ cayleyBall S n := by
  obtain ⟨w, hw⟩ := Monoid.mem_closure_iff_exists_isWordOver.mp
    (hS.submonoid_closure_eq_top ▸ Submonoid.mem_top g)
  exact ⟨w.length,
    cayleyBall_def S w.length ▸ Monoid.mem_pow_iff_exists_isWordOver.mpr ⟨w, hw, rfl⟩⟩

/-- Every $g \in G$ belongs to $B_S(\ell_S(g))$ when `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.mem_cayleyBall_cayleyWordLength {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g : G) : g ∈ cayleyBall S (cayleyWordLength S g) := by
  obtain ⟨n, hn⟩ := hS.exists_mem_cayleyBall g
  exact Nat.sInf_mem (s := {k : ℕ | g ∈ cayleyBall S k}) ⟨n, hn⟩

/-- For `IsFiniteSymmGenSet S`, $\ell_S(g) \le n \iff g \in B_S(n)$. -/
theorem IsFiniteSymmGenSet.cayleyWordLength_le_iff {S : Set G} (hS : IsFiniteSymmGenSet S)
    {g : G} {n : ℕ} : cayleyWordLength S g ≤ n ↔ g ∈ cayleyBall S n :=
  ⟨fun h ↦ cayleyBall_mono hS.one_mem h (hS.mem_cayleyBall_cayleyWordLength g),
    cayleyWordLength_le_of_mem⟩

/-- Closed-ball characterization $B_S(n) = \{g \in G : \ell_S(g) \le n\}$ for
`IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.cayleyBall_eq_setOf_cayleyWordLength_le {S : Set G}
    (hS : IsFiniteSymmGenSet S) (n : ℕ) :
    cayleyBall S n = {g : G | cayleyWordLength S g ≤ n} :=
  Set.ext fun _ ↦ hS.cayleyWordLength_le_iff.symm

/-- For `IsFiniteSymmGenSet S`, $\ell_S(g) = 0 \iff g = 1$. -/
theorem IsFiniteSymmGenSet.cayleyWordLength_eq_zero_iff {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g : G) : cayleyWordLength S g = 0 ↔ g = 1 := by
  rw [← Nat.le_zero, hS.cayleyWordLength_le_iff, cayleyBall_zero, Set.mem_singleton_iff]

/-- Inversion symmetry $\ell_S(g^{-1}) = \ell_S(g)$ for `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.cayleyWordLength_inv {S : Set G} (hS : IsFiniteSymmGenSet S) (g : G) :
    cayleyWordLength S g⁻¹ = cayleyWordLength S g := by
  rw [cayleyWordLength_eq_wordLength hS.one_mem hS.inv_eq_self,
    cayleyWordLength_eq_wordLength hS.one_mem hS.inv_eq_self, wordLength_inv]

/-- Subadditivity $\ell_S(g h) \le \ell_S(g) + \ell_S(h)$ for `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.cayleyWordLength_mul_le {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g h : G) : cayleyWordLength S (g * h) ≤ cayleyWordLength S g + cayleyWordLength S h := by
  rw [hS.cayleyWordLength_le_iff, cayleyBall_add]
  exact ⟨g, hS.mem_cayleyBall_cayleyWordLength g, h, hS.mem_cayleyBall_cayleyWordLength h, rfl⟩

/-- Left-invariant word distance $d_S(g, h) = \ell_S(g^{-1} h)$ on $G$ over $S \subseteq G$. -/
noncomputable def cayleyWordDist (S : Set G) (g h : G) : ℕ := cayleyWordLength S (g⁻¹ * h)

/-- Unfolding identity for `Group.cayleyWordDist`. -/
theorem cayleyWordDist_def (S : Set G) (g h : G) :
    cayleyWordDist S g h = cayleyWordLength S (g⁻¹ * h) := rfl

/-- The Cayley word distance from an element to itself is `0`. -/
@[simp, grind =] theorem cayleyWordDist_self (S : Set G) (g : G) : cayleyWordDist S g g = 0 := by
  rw [cayleyWordDist_def, inv_mul_cancel, cayleyWordLength_one]

/-- The Cayley word distance from `1` to `g` equals the Cayley word length of `g`. -/
@[simp, grind =] theorem cayleyWordDist_one_left (S : Set G) (g : G) :
    cayleyWordDist S 1 g = cayleyWordLength S g := by rw [cayleyWordDist_def, inv_one, one_mul]

/-- Left-translation invariance $d_S(a g, a h) = d_S(g, h)$ of `Group.cayleyWordDist`. -/
theorem cayleyWordDist_mul_left (S : Set G) (a g h : G) :
    cayleyWordDist S (a * g) (a * h) = cayleyWordDist S g h := by
  rw [cayleyWordDist_def, cayleyWordDist_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Symmetry $d_S(g, h) = d_S(h, g)$ of `Group.cayleyWordDist` for `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.cayleyWordDist_comm {S : Set G} (hS : IsFiniteSymmGenSet S) (g h : G) :
    cayleyWordDist S g h = cayleyWordDist S h g := by
  rw [cayleyWordDist_def, ← hS.cayleyWordLength_inv (g⁻¹ * h), mul_inv_rev, inv_inv,
    cayleyWordDist_def]

/-- Nondegeneracy $d_S(g, h) = 0 \iff g = h$ for `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.cayleyWordDist_eq_zero_iff {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g h : G) : cayleyWordDist S g h = 0 ↔ g = h := by
  rw [cayleyWordDist_def, hS.cayleyWordLength_eq_zero_iff, inv_mul_eq_one]

/-- Triangle inequality $d_S(g, k) \le d_S(g, h) + d_S(h, k)$ for `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.cayleyWordDist_triangle {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g h k : G) : cayleyWordDist S g k ≤ cayleyWordDist S g h + cayleyWordDist S h k := by
  have heq : g⁻¹ * k = (g⁻¹ * h) * (h⁻¹ * k) := by group
  rw [cayleyWordDist_def, cayleyWordDist_def, cayleyWordDist_def, heq]
  exact hS.cayleyWordLength_mul_le (g⁻¹ * h) (h⁻¹ * k)

/-- Left-invariant word `MetricSpace` on $G$ induced by `IsFiniteSymmGenSet S`. -/
@[instance_reducible]
noncomputable def IsFiniteSymmGenSet.wordMetricSpace {S : Set G} (hS : IsFiniteSymmGenSet S) :
    MetricSpace G where
  dist g h := (cayleyWordDist S g h : ℝ)
  dist_self g := by simp
  dist_comm g h := by exact_mod_cast hS.cayleyWordDist_comm g h
  dist_triangle g h k := by exact_mod_cast hS.cayleyWordDist_triangle g h k
  eq_of_dist_eq_zero h := (hS.cayleyWordDist_eq_zero_iff _ _).mp (Nat.cast_eq_zero.mp h)

/-- Distance in `IsFiniteSymmGenSet.wordMetricSpace` equals `(cayleyWordDist S g h : ℝ)`. -/
theorem IsFiniteSymmGenSet.wordMetricSpace_dist {S : Set G} (hS : IsFiniteSymmGenSet S) (g h : G) :
    @dist G hS.wordMetricSpace.toDist g h = (cayleyWordDist S g h : ℝ) := rfl
end CayleyBallsAndMetrics

/-! ### Subset-Level Growth Regimes, Growth Degree, and Generator Invariance -/

section SubsetGrowthRegimes
variable {G : Type*} [Group G]

/-- A subset $S \subseteq G$ has **polynomial growth** if $\exists C > 0,\ \exists d \ge 0,\
\forall n \ge 1,\ \gamma_{G, S}(n) \le C n^d$. -/
def HasPolynomialGrowthSet (S : Set G) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ d : ℝ, 0 ≤ d ∧ ∀ n : ℕ, 1 ≤ n → (cayleyGrowth S n : ℝ) ≤ C * (n : ℝ) ^ d

/-- Unfolding identity for `Group.HasPolynomialGrowthSet`. -/
theorem hasPolynomialGrowthSet_def (S : Set G) :
    HasPolynomialGrowthSet S = (∃ C : ℝ, 0 < C ∧ ∃ d : ℝ, 0 ≤ d ∧
      ∀ n : ℕ, 1 ≤ n → (cayleyGrowth S n : ℝ) ≤ C * (n : ℝ) ^ d) := rfl

/-- Characterization of `Group.HasPolynomialGrowthSet`. -/
@[simp, grind =] theorem hasPolynomialGrowthSet_iff {S : Set G} :
    HasPolynomialGrowthSet S ↔ ∃ C : ℝ, 0 < C ∧ ∃ d : ℝ, 0 ≤ d ∧
      ∀ n : ℕ, 1 ≤ n → (cayleyGrowth S n : ℝ) ≤ C * (n : ℝ) ^ d := Iff.rfl

/-- A subset $S \subseteq G$ has **weakly polynomial growth** if $\gamma_{G, S}(u_k) \le C u_k^d$
along some strictly increasing sequence $u : \mathbb{N} \to \mathbb{N}$ with $1 \le u_0$. -/
def HasWeaklyPolynomialGrowthSet (S : Set G) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ d : ℝ, 0 ≤ d ∧ ∃ u : ℕ → ℕ,
    StrictMono u ∧ 1 ≤ u 0 ∧ ∀ k : ℕ, (cayleyGrowth S (u k) : ℝ) ≤ C * (u k : ℝ) ^ d

/-- Unfolding identity for `Group.HasWeaklyPolynomialGrowthSet`. -/
theorem hasWeaklyPolynomialGrowthSet_def (S : Set G) :
    HasWeaklyPolynomialGrowthSet S = (∃ C : ℝ, 0 < C ∧ ∃ d : ℝ, 0 ≤ d ∧ ∃ u : ℕ → ℕ,
      StrictMono u ∧ 1 ≤ u 0 ∧ ∀ k : ℕ, (cayleyGrowth S (u k) : ℝ) ≤ C * (u k : ℝ) ^ d) := rfl

/-- Characterization of `Group.HasWeaklyPolynomialGrowthSet`. -/
@[simp, grind =] theorem hasWeaklyPolynomialGrowthSet_iff {S : Set G} :
    HasWeaklyPolynomialGrowthSet S ↔ ∃ C : ℝ, 0 < C ∧ ∃ d : ℝ, 0 ≤ d ∧ ∃ u : ℕ → ℕ,
      StrictMono u ∧ 1 ≤ u 0 ∧ ∀ k : ℕ, (cayleyGrowth S (u k) : ℝ) ≤ C * (u k : ℝ) ^ d := Iff.rfl

/-- Polynomial growth implies weakly polynomial growth along $u_k = k + 1$. -/
theorem HasPolynomialGrowthSet.hasWeaklyPolynomialGrowthSet {S : Set G}
    (h : HasPolynomialGrowthSet S) : HasWeaklyPolynomialGrowthSet S :=
  let ⟨C, hC, d, hd, hb⟩ := h
  ⟨C, hC, d, hd, fun k ↦ k + 1, fun _ _ hab ↦ Nat.add_lt_add_right hab 1, le_rfl,
    fun k ↦ hb (k + 1) (Nat.succ_le_succ (Nat.zero_le k))⟩

/-- Polynomial growth degree infimum $d(G, S) \in [0, \infty]$ of $(G, S)$. -/
noncomputable def polynomialGrowthDegree (S : Set G) : ℝ≥0∞ :=
  sInf ((fun d : ℝ≥0 ↦ (d : ℝ≥0∞)) ''
    {d : ℝ≥0 | ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (cayleyGrowth S n : ℝ) ≤ C * (n : ℝ) ^ (d : ℝ)})

/-- Unfolding identity for `Group.polynomialGrowthDegree`. -/
theorem polynomialGrowthDegree_def (S : Set G) :
    polynomialGrowthDegree S = sInf ((fun d : ℝ≥0 ↦ (d : ℝ≥0∞)) ''
      {d : ℝ≥0 | ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, 1 ≤ n → (cayleyGrowth S n : ℝ) ≤ C * (n : ℝ) ^ (d : ℝ)}) := rfl

/-- Upper bound on `Group.polynomialGrowthDegree` from an explicit polynomial growth witness. -/
theorem polynomialGrowthDegree_le_of_bound {S : Set G} {d : ℝ≥0} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ n : ℕ, 1 ≤ n → (cayleyGrowth S n : ℝ) ≤ C * (n : ℝ) ^ (d : ℝ)) :
    polynomialGrowthDegree S ≤ d := sInf_le ⟨d, ⟨C, hC, hbound⟩, rfl⟩

/-- Lower-bound characterization of `Group.polynomialGrowthDegree`. -/
theorem le_polynomialGrowthDegree_iff {S : Set G} {a : ℝ≥0∞} :
    a ≤ polynomialGrowthDegree S ↔
      ∀ d : ℝ≥0,
        (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (cayleyGrowth S n : ℝ) ≤ C * (n : ℝ) ^ (d : ℝ)) →
        a ≤ d := by
  rw [polynomialGrowthDegree_def, le_sInf_iff, Set.forall_mem_image]; rfl

/-- `polynomialGrowthDegree S ≠ ⊤` iff `HasPolynomialGrowthSet S`. -/
theorem polynomialGrowthDegree_ne_top_iff {S : Set G} :
    polynomialGrowthDegree S ≠ ⊤ ↔ HasPolynomialGrowthSet S := by
  rw [polynomialGrowthDegree_def, ne_eq, sInf_eq_top]
  refine ⟨fun h ↦ ?_, fun ⟨C, hC, d, hd, hbound⟩ htop ↦ ?_⟩
  · push Not at h; rcases h with ⟨_, ⟨d, ⟨C, hC, hbound⟩, rfl⟩, -⟩
    exact ⟨C, hC, (d : ℝ), d.coe_nonneg, hbound⟩
  · let d₀ : ℝ≥0 := ⟨d, hd⟩
    exact ENNReal.coe_ne_top (htop (d₀ : ℝ≥0∞) ⟨d₀, ⟨C, hC, hbound⟩, rfl⟩)

/-- `polynomialGrowthDegree S = ⊤` iff `¬ HasPolynomialGrowthSet S`. -/
theorem polynomialGrowthDegree_eq_top_iff {S : Set G} :
    polynomialGrowthDegree S = ⊤ ↔ ¬ HasPolynomialGrowthSet S :=
  (not_iff_comm.mp polynomialGrowthDegree_ne_top_iff).symm

/-- The empty subset has polynomial growth degree `0`. -/
@[simp] theorem polynomialGrowthDegree_empty : polynomialGrowthDegree (∅ : Set G) = 0 := by
  refine nonpos_iff_eq_zero.mp (polynomialGrowthDegree_le_of_bound (d := 0) zero_lt_one ?_)
  rintro (_ | k) hn; · omega
  · simp [cayleyGrowth_def, pow_succ]

/-- A subset $S \subseteq G$ has **superpolynomial growth** if for every $C > 0$ and $d \ge 0$
eventually $C n^d < \gamma_{G, S}(n)$. -/
def HasSuperpolynomialGrowthSet (S : Set G) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ d : ℝ, 0 ≤ d →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * (n : ℝ) ^ d < (cayleyGrowth S n : ℝ)

/-- Unfolding identity for `Group.HasSuperpolynomialGrowthSet`. -/
theorem hasSuperpolynomialGrowthSet_def (S : Set G) :
    HasSuperpolynomialGrowthSet S = (∀ C : ℝ, 0 < C → ∀ d : ℝ, 0 ≤ d →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * (n : ℝ) ^ d < (cayleyGrowth S n : ℝ)) := rfl

/-- Characterization of `Group.HasSuperpolynomialGrowthSet`. -/
@[simp, grind =] theorem hasSuperpolynomialGrowthSet_iff {S : Set G} :
    HasSuperpolynomialGrowthSet S ↔ ∀ C : ℝ, 0 < C → ∀ d : ℝ, 0 ≤ d →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * (n : ℝ) ^ d < (cayleyGrowth S n : ℝ) := Iff.rfl

/-- Superpolynomial growth is the exact logical negation of weakly polynomial growth. -/
theorem hasSuperpolynomialGrowthSet_iff_not_hasWeaklyPolynomialGrowthSet {S : Set G} :
    HasSuperpolynomialGrowthSet S ↔ ¬ HasWeaklyPolynomialGrowthSet S := by
  refine ⟨fun hsup ⟨C, hC, d, hd, u, hu_mono, _, hbound⟩ ↦ ?_, fun hnot C hC d hd ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hsup C hC d hd
    exact (hN (u N) (hu_mono.id_le N)).not_ge (hbound N)
  · by_contra hbad; push Not at hbad; choose nxt hnxt_ge hnxt_le using hbad
    let u : ℕ → ℕ := fun k ↦ Nat.rec (nxt 1) (fun _ prev ↦ nxt (prev + 1)) k
    have hu_mono : StrictMono u := strictMono_nat_of_lt_succ fun k ↦ hnxt_ge (u k + 1)
    exact hnot ⟨C, hC, d, hd, u, hu_mono, hnxt_ge 1, fun k ↦ by
      cases k with | zero => exact hnxt_le 1 | succ k => exact hnxt_le (u k + 1)⟩

/-- Fekete exponential growth rate $\omega(G, S) = \inf_{n \ge 1} \gamma_{G, S}(n)^{1/n} \in
\mathbb{R}$. -/
noncomputable def cayleyGrowthRate (S : Set G) : ℝ :=
  sInf ((fun n : ℕ ↦ (cayleyGrowth S n : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1)

/-- Unfolding identity for `Group.cayleyGrowthRate`. -/
theorem cayleyGrowthRate_def (S : Set G) :
    cayleyGrowthRate S = sInf ((fun n : ℕ ↦ (cayleyGrowth S n : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1) := rfl

/-- For finite $S \subseteq G$ and $n \ne 0$, $\omega(G, S) \le \gamma_{G, S}(n)^{1/n}$. -/
theorem cayleyGrowthRate_le_rpow {S : Set G} (hfin : S.Finite) {n : ℕ} (hn : n ≠ 0) :
    cayleyGrowthRate S ≤ (cayleyGrowth S n : ℝ) ^ (n : ℝ)⁻¹ :=
  (submultiplicative_cayleyGrowth hfin).lim_le_rpow (fun _ ↦ Nat.cast_nonneg _) hn

/-- **Fekete's limit**: $\gamma_{G, S}(n)^{1/n} \to \omega(G, S)$ for finite $S \subseteq G$. -/
theorem tendsto_cayleyGrowth_rpow_inv {S : Set G} (hfin : S.Finite) :
    Tendsto (fun n : ℕ ↦ (cayleyGrowth S n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 (cayleyGrowthRate S)) :=
  (submultiplicative_cayleyGrowth hfin).tendsto_lim (fun _ ↦ Nat.cast_nonneg _)

/-- For $S : \mathrm{Finset}\ G$ with $1 \in S$ and $(S : \mathrm{Set}\ G)^{-1} = S$,
`cayleyGrowthRate (S : Set G) = growthRate S`. -/
theorem cayleyGrowthRate_coe_eq (S : Finset G) (h1 : (1 : G) ∈ S)
    (hinv : (S : Set G)⁻¹ = (S : Set G)) : cayleyGrowthRate (S : Set G) = growthRate S := by
  simp only [cayleyGrowthRate_def, growthRate_def, cayleyGrowth_coe_eq S h1 hinv]

/-- For finite $S \subseteq G$ with $1 \in S$, $1 \le \omega(G, S)$. -/
theorem one_le_cayleyGrowthRate {S : Set G} (hfin : S.Finite) (h1 : (1 : G) ∈ S) :
    1 ≤ cayleyGrowthRate S := by
  rw [cayleyGrowthRate_def]
  refine le_csInf ⟨(cayleyGrowth S 1 : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹, 1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨n, _, rfl⟩
  exact Real.one_le_rpow (by exact_mod_cast one_le_cayleyGrowth hfin h1 n)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- The singleton identity set `{1}` has exponential growth rate `1`. -/
@[simp] theorem cayleyGrowthRate_singleton_one : cayleyGrowthRate ({(1 : G)} : Set G) = 1 := by
  have hfin : ({(1 : G)} : Set G).Finite := Set.finite_singleton 1
  exact le_antisymm (by simpa using cayleyGrowthRate_le_rpow hfin one_ne_zero)
    (one_le_cayleyGrowthRate hfin (Set.mem_singleton 1))

/-- Lower bound $\omega(G, S)^n \le \gamma_{G, S}(n)$ for finite $S \ni 1$ and $1 \le n$. -/
theorem pow_cayleyGrowthRate_le {S : Set G} (hfin : S.Finite) (h1 : (1 : G) ∈ S) {n : ℕ}
    (hn : 1 ≤ n) : cayleyGrowthRate S ^ n ≤ (cayleyGrowth S n : ℝ) := by
  have hle := cayleyGrowthRate_le_rpow hfin (Nat.ne_of_gt hn)
  have hr1 : 1 ≤ cayleyGrowthRate S := one_le_cayleyGrowthRate hfin h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc cayleyGrowthRate S ^ n = cayleyGrowthRate S ^ (n : ℝ) :=
        (Real.rpow_natCast (cayleyGrowthRate S) n).symm
    _ ≤ ((cayleyGrowth S n : ℝ) ^ (n : ℝ)⁻¹) ^ (n : ℝ) :=
        Real.rpow_le_rpow (zero_le_one.trans hr1) hle hn_pos.le
    _ = (cayleyGrowth S n : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]

/-- A subset $S \subseteq G$ has **subexponential growth** if $S$ is finite, $1 \in S$, and
$\omega(G, S) \le 1$. -/
def HasSubexponentialGrowthSet (S : Set G) : Prop :=
  S.Finite ∧ (1 : G) ∈ S ∧ cayleyGrowthRate S ≤ 1

/-- Unfolding identity for `Group.HasSubexponentialGrowthSet`. -/
theorem hasSubexponentialGrowthSet_def (S : Set G) :
    HasSubexponentialGrowthSet S = (S.Finite ∧ (1 : G) ∈ S ∧ cayleyGrowthRate S ≤ 1) := rfl

/-- Characterization of `Group.HasSubexponentialGrowthSet`. -/
@[simp, grind =] theorem hasSubexponentialGrowthSet_iff {S : Set G} :
    HasSubexponentialGrowthSet S ↔ S.Finite ∧ (1 : G) ∈ S ∧ cayleyGrowthRate S ≤ 1 := Iff.rfl

/-- A subset $S \subseteq G$ has **exponential growth** if $S$ is finite, $1 \in S$, and
$1 < \omega(G, S)$. -/
def HasExponentialGrowthSet (S : Set G) : Prop :=
  S.Finite ∧ (1 : G) ∈ S ∧ 1 < cayleyGrowthRate S

/-- Unfolding identity for `Group.HasExponentialGrowthSet`. -/
theorem hasExponentialGrowthSet_def (S : Set G) :
    HasExponentialGrowthSet S = (S.Finite ∧ (1 : G) ∈ S ∧ 1 < cayleyGrowthRate S) := rfl

/-- Characterization of `Group.HasExponentialGrowthSet`. -/
@[simp, grind =] theorem hasExponentialGrowthSet_iff {S : Set G} :
    HasExponentialGrowthSet S ↔ S.Finite ∧ (1 : G) ∈ S ∧ 1 < cayleyGrowthRate S := Iff.rfl

/-- Exponential subset growth and subexponential subset growth are mutually exclusive. -/
theorem HasExponentialGrowthSet.not_hasSubexponentialGrowthSet {S : Set G}
    (h : HasExponentialGrowthSet S) : ¬ HasSubexponentialGrowthSet S :=
  fun hsub ↦ not_lt_of_ge hsub.2.2 h.2.2

/-- Exponential subset growth implies superpolynomial subset growth. -/
theorem HasExponentialGrowthSet.hasSuperpolynomialGrowthSet {S : Set G}
    (h : HasExponentialGrowthSet S) : HasSuperpolynomialGrowthSet S := by
  rcases h with ⟨hfin, h1, hgt⟩; intro C hC d hd
  let r : ℝ := cayleyGrowthRate S; obtain ⟨k, hk⟩ := exists_nat_ge d
  have htend := tendsto_pow_const_div_const_pow_of_one_lt k hgt
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (inv_pos.mpr (by linarith : 0 < C + 1))))
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hr_pos : 0 < r ^ n := pow_pos (zero_lt_one.trans hgt) n
  have hdiv : (n : ℝ) ^ k / r ^ n < (C + 1)⁻¹ := hN₀ n ((le_max_left N₀ 1).trans hn)
  have hmul : (C + 1) * (n : ℝ) ^ k < r ^ n := by
    have hstep := mul_lt_mul_of_pos_left ((div_lt_iff₀ hr_pos).mp hdiv) (by linarith : 0 < C + 1)
    rwa [← mul_assoc, mul_inv_cancel₀ (by linarith : C + 1 ≠ 0), one_mul] at hstep
  have hd_le_k : (n : ℝ) ^ d ≤ (n : ℝ) ^ k := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hk
  have h1_rpow : 1 ≤ (n : ℝ) ^ d := Real.one_le_rpow (by exact_mod_cast hn1) hd
  calc C * (n : ℝ) ^ d < (C + 1) * (n : ℝ) ^ d := by linarith
    _ ≤ (C + 1) * (n : ℝ) ^ k := mul_le_mul_of_nonneg_left hd_le_k (by linarith)
    _ < r ^ n := hmul
    _ ≤ (cayleyGrowth S n : ℝ) := pow_cayleyGrowthRate_le hfin h1 hn1

/-! ### Generator Invariance and Group-Level Growth Bridges -/

/-- Every finite $T \subseteq G$ lies in $B_S(L)$ for some $L \ge 1$ when `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.exists_subset_cayleyBall_of_finite {S : Set G}
    (hS : IsFiniteSymmGenSet S) {T : Set G} (hT : T.Finite) :
    ∃ L : ℕ, 1 ≤ L ∧ T ⊆ cayleyBall S L := by
  refine Set.Finite.induction_on T hT ⟨1, le_rfl, Set.empty_subset _⟩ ?_
  rintro a s - - ⟨L₀, hL₀, hs⟩; obtain ⟨m, hm⟩ := hS.exists_mem_cayleyBall a
  exact ⟨max L₀ m, hL₀.trans (le_max_left L₀ m), Set.insert_subset
    (cayleyBall_mono hS.one_mem (le_max_right L₀ m) hm)
    (hs.trans (cayleyBall_mono hS.one_mem (le_max_left L₀ m)))⟩

/-- If $S_1 \subseteq B_{S_2}(L)$, then $B_{S_1}(n) \subseteq B_{S_2}(L n)$ for every $n$. -/
theorem cayleyBall_subset_mul_of_subset {S₁ S₂ : Set G} {L : ℕ} (hsub : S₁ ⊆ cayleyBall S₂ L)
    (n : ℕ) : cayleyBall S₁ n ⊆ cayleyBall S₂ (L * n) := by
  induction n with
  | zero => rw [Nat.mul_zero, cayleyBall_zero, cayleyBall_zero]
  | succ n ih =>
    rw [cayleyBall_succ, Nat.mul_succ, cayleyBall_add]; exact Set.mul_subset_mul ih hsub

/-- Bi-Lipschitz comparison of Cayley balls across `Group.IsFiniteSymmGenSet`. -/
theorem exists_cayleyBall_subset_mul_of_isFiniteSymmGenSet {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ n : ℕ,
      cayleyBall S₁ n ⊆ cayleyBall S₂ (L * n) ∧ cayleyBall S₂ n ⊆ cayleyBall S₁ (L * n) := by
  obtain ⟨L₁, hL₁, hsub₁⟩ := hS₂.exists_subset_cayleyBall_of_finite hS₁.finite
  obtain ⟨L₂, _, hsub₂⟩ := hS₁.exists_subset_cayleyBall_of_finite hS₂.finite
  let L := max L₁ L₂
  have h1 : S₁ ⊆ cayleyBall S₂ L := hsub₁.trans (cayleyBall_mono hS₂.one_mem (le_max_left L₁ L₂))
  have h2 : S₂ ⊆ cayleyBall S₁ L := hsub₂.trans (cayleyBall_mono hS₁.one_mem (le_max_right L₁ L₂))
  exact ⟨L, hL₁.trans (le_max_left L₁ L₂),
    fun n ↦ ⟨cayleyBall_subset_mul_of_subset h1 n, cayleyBall_subset_mul_of_subset h2 n⟩⟩

private lemma exists_cayleyGrowth_le_mul_of_isFiniteSymmGenSet {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) :
    ∃ L : ℕ, 1 ≤ L ∧ (∀ n : ℕ, cayleyGrowth S₁ n ≤ cayleyGrowth S₂ (L * n)) ∧
      (∀ n : ℕ, cayleyGrowth S₂ n ≤ cayleyGrowth S₁ (L * n)) :=
  let ⟨L, hL, hb⟩ := exists_cayleyBall_subset_mul_of_isFiniteSymmGenSet hS₁ hS₂
  ⟨L, hL, fun n ↦ Set.ncard_le_ncard (hb n).1 (finite_cayleyBall hS₂.finite (L * n)),
    fun n ↦ Set.ncard_le_ncard (hb n).2 (finite_cayleyBall hS₁.finite (L * n))⟩

/-- Transfer of `Group.HasPolynomialGrowthSet` across linear radius rescaling of Cayley growth. -/
theorem hasPolynomialGrowthSet_of_cayleyGrowth_le_mul {S₁ S₂ : Set G} {L : ℕ} (hL : 1 ≤ L)
    (hle : ∀ n : ℕ, cayleyGrowth S₁ n ≤ cayleyGrowth S₂ (L * n)) (h₂ : HasPolynomialGrowthSet S₂) :
    HasPolynomialGrowthSet S₁ := by
  rcases h₂ with ⟨C, hC, d, hd, hbound⟩
  refine ⟨C * (L : ℝ) ^ d, by positivity, d, hd, fun n hn ↦ ?_⟩
  calc (cayleyGrowth S₁ n : ℝ) ≤ (cayleyGrowth S₂ (L * n) : ℝ) := by exact_mod_cast hle n
    _ ≤ C * ((L * n : ℕ) : ℝ) ^ d := hbound (L * n) (Nat.mul_le_mul hL hn)
    _ = C * (L : ℝ) ^ d * (n : ℝ) ^ d := by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg L) (Nat.cast_nonneg n), mul_assoc]

/-- Generator invariance of polynomial subset growth across `Group.IsFiniteSymmGenSet`. -/
theorem hasPolynomialGrowthSet_iff_of_isFiniteSymmGenSet {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) :
    HasPolynomialGrowthSet S₁ ↔ HasPolynomialGrowthSet S₂ := by
  obtain ⟨_, hL, h₁₂, h₂₁⟩ := exists_cayleyGrowth_le_mul_of_isFiniteSymmGenSet hS₁ hS₂
  exact ⟨hasPolynomialGrowthSet_of_cayleyGrowth_le_mul hL h₂₁,
    hasPolynomialGrowthSet_of_cayleyGrowth_le_mul hL h₁₂⟩

/-- Monotonicity of `Group.polynomialGrowthDegree` under linear radius rescaling. -/
theorem polynomialGrowthDegree_le_of_cayleyGrowth_le_mul {S₁ S₂ : Set G} {L : ℕ} (hL : 1 ≤ L)
    (hle : ∀ n : ℕ, cayleyGrowth S₁ n ≤ cayleyGrowth S₂ (L * n)) :
    polynomialGrowthDegree S₁ ≤ polynomialGrowthDegree S₂ := by
  apply sInf_le_sInf; rintro _ ⟨d, ⟨C, hC, hbound⟩, rfl⟩
  refine ⟨d, ⟨C * (L : ℝ) ^ (d : ℝ), by positivity, fun n hn ↦ ?_⟩, rfl⟩
  calc (cayleyGrowth S₁ n : ℝ) ≤ (cayleyGrowth S₂ (L * n) : ℝ) := by exact_mod_cast hle n
    _ ≤ C * ((L * n : ℕ) : ℝ) ^ (d : ℝ) := hbound (L * n) (Nat.mul_le_mul hL hn)
    _ = C * (L : ℝ) ^ (d : ℝ) * (n : ℝ) ^ (d : ℝ) := by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg L) (Nat.cast_nonneg n), mul_assoc]

/-- Generator invariance of `Group.polynomialGrowthDegree` across `Group.IsFiniteSymmGenSet`. -/
theorem polynomialGrowthDegree_eq_of_isFiniteSymmGenSet {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) :
    polynomialGrowthDegree S₁ = polynomialGrowthDegree S₂ := by
  obtain ⟨_, hL, h₁₂, h₂₁⟩ := exists_cayleyGrowth_le_mul_of_isFiniteSymmGenSet hS₁ hS₂
  exact le_antisymm (polynomialGrowthDegree_le_of_cayleyGrowth_le_mul hL h₁₂)
    (polynomialGrowthDegree_le_of_cayleyGrowth_le_mul hL h₂₁)

/-- Transfer of `Group.HasWeaklyPolynomialGrowthSet` across linear radius rescaling. -/
theorem hasWeaklyPolynomialGrowthSet_of_cayleyGrowth_le_mul {S₁ S₂ : Set G} {L : ℕ} (hL : 1 ≤ L)
    (hfin₂ : S₂.Finite) (h1₂ : (1 : G) ∈ S₂)
    (hle : ∀ n : ℕ, cayleyGrowth S₁ n ≤ cayleyGrowth S₂ (L * n))
    (h₂ : HasWeaklyPolynomialGrowthSet S₂) : HasWeaklyPolynomialGrowthSet S₁ := by
  rcases h₂ with ⟨C, hC, d, hd, u, hu_mono, _, hbound⟩; have hL0 : 0 < L := hL
  let idx : ℕ → ℕ := fun k ↦ Nat.rec L (fun _ prev ↦ L * (u prev / L + 1)) k
  let v : ℕ → ℕ := fun k ↦ u (idx k) / L
  have hv_mono : StrictMono v := strictMono_nat_of_lt_succ fun k ↦ by
    have hid : L * (v k + 1) ≤ u (L * (v k + 1)) := hu_mono.id_le (L * (v k + 1))
    have hdiv := Nat.div_le_div_right (c := L) hid
    rwa [Nat.mul_div_right (v k + 1) hL0] at hdiv
  have hv0 : 1 ≤ v 0 := by
    have hid : L ≤ u L := hu_mono.id_le L
    simpa [v, idx, Nat.div_self hL0] using Nat.div_le_div_right (c := L) hid
  refine ⟨C * (2 * (L : ℝ)) ^ d, by positivity, d, hd, v, hv_mono, hv0, fun k ↦ ?_⟩
  have hvk : 1 ≤ v k := hv0.trans (hv_mono.monotone (Nat.zero_le k))
  have hmul_le : L * v k ≤ u (idx k) := Nat.mul_div_le (u (idx k)) L
  have hu_le : u (idx k) ≤ 2 * L * v k := by
    have hdm : L * v k + u (idx k) % L = u (idx k) := Nat.div_add_mod (u (idx k)) L
    have hmod := Nat.mod_lt (u (idx k)) hL0; nlinarith
  calc (cayleyGrowth S₁ (v k) : ℝ) ≤ (cayleyGrowth S₂ (L * v k) : ℝ) := by exact_mod_cast hle (v k)
    _ ≤ (cayleyGrowth S₂ (u (idx k)) : ℝ) := by exact_mod_cast cayleyGrowth_mono hfin₂ h1₂ hmul_le
    _ ≤ C * (u (idx k) : ℝ) ^ d := hbound (idx k)
    _ ≤ C * ((2 * L * v k : ℕ) : ℝ) ^ d := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hu_le) hd) hC.le
    _ = C * (2 * (L : ℝ)) ^ d * (v k : ℝ) ^ d := by
        push_cast; rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg (v k)), mul_assoc]

/-- Generator invariance of weakly polynomial subset growth across `Group.IsFiniteSymmGenSet`. -/
theorem hasWeaklyPolynomialGrowthSet_iff_of_isFiniteSymmGenSet {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) :
    HasWeaklyPolynomialGrowthSet S₁ ↔ HasWeaklyPolynomialGrowthSet S₂ := by
  obtain ⟨_, hL, h₁₂, h₂₁⟩ := exists_cayleyGrowth_le_mul_of_isFiniteSymmGenSet hS₁ hS₂
  exact ⟨hasWeaklyPolynomialGrowthSet_of_cayleyGrowth_le_mul hL hS₁.finite hS₁.one_mem h₂₁,
    hasWeaklyPolynomialGrowthSet_of_cayleyGrowth_le_mul hL hS₂.finite hS₂.one_mem h₁₂⟩

/-- Generator invariance of superpolynomial subset growth across `Group.IsFiniteSymmGenSet`. -/
theorem hasSuperpolynomialGrowthSet_iff_of_isFiniteSymmGenSet {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) :
    HasSuperpolynomialGrowthSet S₁ ↔ HasSuperpolynomialGrowthSet S₂ := by
  rw [hasSuperpolynomialGrowthSet_iff_not_hasWeaklyPolynomialGrowthSet,
    hasSuperpolynomialGrowthSet_iff_not_hasWeaklyPolynomialGrowthSet,
    hasWeaklyPolynomialGrowthSet_iff_of_isFiniteSymmGenSet hS₁ hS₂]

private lemma exists_finset_bridge_of_isFiniteSymmGenSet {S : Set G} (hS : IsFiniteSymmGenSet S) :
    ∃ F : Finset G, Subgroup.closure (F : Set G) = ⊤ ∧
      (∀ n : ℕ, cayleyGrowth S n = wordGrowth F n) ∧ cayleyGrowthRate S = growthRate F := by
  classical
  let F : Finset G := hS.finite.toFinset; have hF : (F : Set G) = S := hS.finite.coe_toFinset
  have h1F : (1 : G) ∈ F := hS.finite.mem_toFinset.mpr hS.one_mem
  have hinvF : (F : Set G)⁻¹ = (F : Set G) := by rw [hF, hS.inv_eq_self]
  exact ⟨F, by rw [hF, hS.closure_eq_top],
    fun n ↦ by rw [← hF, cayleyGrowth_coe_eq F h1F hinvF n],
    by rw [← hF, cayleyGrowthRate_coe_eq F h1F hinvF]⟩

/-- **Bridge between subset-level and group-level polynomial growth**: for `IsFiniteSymmGenSet S`,
`Group.HasPolynomialGrowthSet S ↔ Group.HasPolynomialGrowth G`. -/
theorem IsFiniteSymmGenSet.hasPolynomialGrowthSet_iff_hasPolynomialGrowth {S : Set G}
    (hS : IsFiniteSymmGenSet S) : HasPolynomialGrowthSet S ↔ HasPolynomialGrowth G := by
  obtain ⟨F, hclF, hgrowth, -⟩ := exists_finset_bridge_of_isFiniteSymmGenSet hS
  refine ⟨?_, fun hG ↦ ?_⟩
  · rintro ⟨C, _, d, _, hbound⟩
    obtain ⟨C₀, hC₀⟩ := exists_nat_ge (max C 1); obtain ⟨d₀, hd₀⟩ := exists_nat_ge d
    have hC₀_pos : 1 ≤ C₀ := by
      have h1 : (1 : ℝ) ≤ C₀ := (le_max_right C 1).trans hC₀; exact_mod_cast h1
    refine hasPolynomialGrowth_iff_exists_bound.mpr ⟨F, hclF, C₀, d₀, hC₀_pos, fun n hn ↦ ?_⟩
    have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hreal : (wordGrowth F n : ℝ) ≤ (C₀ * n ^ d₀ : ℕ) := by
      push_cast
      calc (wordGrowth F n : ℝ) = (cayleyGrowth S n : ℝ) := (hgrowth n).symm ▸ rfl
        _ ≤ C * (n : ℝ) ^ d := hbound n hn
        _ ≤ (C₀ : ℝ) * (n : ℝ) ^ (d₀ : ℝ) := mul_le_mul ((le_max_left C 1).trans hC₀)
              (Real.rpow_le_rpow_of_exponent_le hn_real hd₀) (by positivity) (Nat.cast_nonneg C₀)
        _ = (C₀ : ℝ) * (n : ℝ) ^ d₀ := by rw [Real.rpow_natCast]
    exact_mod_cast hreal
  · obtain ⟨d, hd⟩ := hG.exists_growthLe_pow hclF
    obtain ⟨C, hC, hbound⟩ := growthLe_pow_iff_exists_const_mul.mp hd
    refine ⟨C, by exact_mod_cast hC, d, Nat.cast_nonneg d, fun n hn ↦ ?_⟩
    rw [hgrowth n, Real.rpow_natCast]; exact_mod_cast hbound n hn

/-- **Bridge between subset-level and group-level subexponential growth**: for
`IsFiniteSymmGenSet S`, `Group.HasSubexponentialGrowthSet S ↔ Group.HasSubexponentialGrowth G`. -/
theorem IsFiniteSymmGenSet.hasSubexponentialGrowthSet_iff_hasSubexponentialGrowth {S : Set G}
    (hS : IsFiniteSymmGenSet S) : HasSubexponentialGrowthSet S ↔ HasSubexponentialGrowth G := by
  obtain ⟨F, hclF, -, hrate⟩ := exists_finset_bridge_of_isFiniteSymmGenSet hS
  exact ⟨fun hsub ↦ hasSubexponentialGrowth_iff_exists.mpr
      ⟨F, hclF, le_antisymm (hrate ▸ hsub.2.2) (one_le_growthRate F)⟩,
    fun hG ↦ ⟨hS.finite, hS.one_mem, (hrate.trans (hG.growthRate_eq_one hclF)).le⟩⟩

/-- **Bridge between subset-level and group-level exponential growth**: for `IsFiniteSymmGenSet S`,
`Group.HasExponentialGrowthSet S ↔ Group.HasExponentialGrowth G`. -/
theorem IsFiniteSymmGenSet.hasExponentialGrowthSet_iff_hasExponentialGrowth {S : Set G}
    (hS : IsFiniteSymmGenSet S) : HasExponentialGrowthSet S ↔ HasExponentialGrowth G := by
  obtain ⟨F, hclF, -, hrate⟩ := exists_finset_bridge_of_isFiniteSymmGenSet hS
  exact ⟨fun hexp ↦ hasExponentialGrowth_iff_exists.mpr ⟨F, hclF, hrate ▸ hexp.2.2⟩,
    fun hG ↦ ⟨hS.finite, hS.one_mem, hrate.symm ▸ hG.one_lt_growthRate hclF⟩⟩

/-- Generator invariance of subexponential subset growth across `Group.IsFiniteSymmGenSet`. -/
theorem hasSubexponentialGrowthSet_iff_of_isFiniteSymmGenSet {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) :
    HasSubexponentialGrowthSet S₁ ↔ HasSubexponentialGrowthSet S₂ :=
  hS₁.hasSubexponentialGrowthSet_iff_hasSubexponentialGrowth.trans
    hS₂.hasSubexponentialGrowthSet_iff_hasSubexponentialGrowth.symm

/-- Generator invariance of exponential subset growth across `Group.IsFiniteSymmGenSet`. -/
theorem hasExponentialGrowthSet_iff_of_isFiniteSymmGenSet {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) :
    HasExponentialGrowthSet S₁ ↔ HasExponentialGrowthSet S₂ :=
  hS₁.hasExponentialGrowthSet_iff_hasExponentialGrowth.trans
    hS₂.hasExponentialGrowthSet_iff_hasExponentialGrowth.symm
end SubsetGrowthRegimes

/-! ### Concrete `[Nontrivial]` Growth Regime Witnesses -/

section GrowthWitnesses

/-- Standard finite symmetric generating set $\{1, \mathrm{ofAdd}(1), \mathrm{ofAdd}(-1)\}$ of
`Multiplicative ℤ`. -/
def intSymmGenSet : Set (Multiplicative ℤ) := symmUnit {Multiplicative.ofAdd 1}

/-- Unfolding identity for `Group.intSymmGenSet`. -/
theorem intSymmGenSet_def : intSymmGenSet = symmUnit {Multiplicative.ofAdd (1 : ℤ)} := rfl

/-- Membership characterization for `Group.intSymmGenSet`. -/
@[simp, grind =] theorem mem_intSymmGenSet_iff {x : Multiplicative ℤ} :
    x ∈ intSymmGenSet ↔
      x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd (-1) ∨ x = 1 := by
  rw [intSymmGenSet_def, mem_symmUnit_iff, Set.mem_singleton_iff, Set.mem_singleton_iff,
    inv_eq_iff_eq_inv, ← ofAdd_neg]

/-- `Group.intSymmGenSet` satisfies `Group.IsFiniteSymmGenSet` in `Multiplicative ℤ`. -/
theorem isFiniteSymmGenSet_intSymmGenSet : IsFiniteSymmGenSet intSymmGenSet := by
  refine isFiniteSymmGenSet_symmUnit (Set.finite_singleton _) (eq_top_iff.mpr fun x _ ↦ ?_)
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure {Multiplicative.ofAdd (1 : ℤ)} :=
    Subgroup.subset_closure (Set.mem_singleton _)
  simpa only [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd] using
    Subgroup.zpow_mem _ h1 (Multiplicative.toAdd x)

/-- Identity membership `1 ∈ intSymmGenSet`. -/
theorem one_mem_intSymmGenSet : (1 : Multiplicative ℤ) ∈ intSymmGenSet :=
  isFiniteSymmGenSet_intSymmGenSet.one_mem

/-- Inversion symmetry `intSymmGenSet⁻¹ = intSymmGenSet`. -/
@[simp] theorem inv_intSymmGenSet : intSymmGenSet⁻¹ = intSymmGenSet :=
  isFiniteSymmGenSet_intSymmGenSet.inv_eq_self

/-- `Group.intSymmGenSet` generates `Multiplicative ℤ`. -/
@[simp] theorem closure_intSymmGenSet : Subgroup.closure intSymmGenSet = ⊤ :=
  isFiniteSymmGenSet_intSymmGenSet.closure_eq_top

/-- Negative `[Nontrivial]` witness: `{1}` is not a finite symmetric generating set of
`Multiplicative ℤ`. -/
theorem not_isFiniteSymmGenSet_singleton_one :
    ¬ IsFiniteSymmGenSet ({(1 : Multiplicative ℤ)} : Set (Multiplicative ℤ)) := fun h ↦ by
  have hmem : Multiplicative.ofAdd (1 : ℤ) ∈
      Subgroup.closure ({(1 : Multiplicative ℤ)} : Set (Multiplicative ℤ)) :=
    h.closure_eq_top ▸ Subgroup.mem_top _
  rw [Subgroup.closure_singleton_one, Subgroup.mem_bot] at hmem
  have h0 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd hmem; omega

private lemma mem_cayleyBall_intSymmGenSet_iff (n : ℕ) (x : Multiplicative ℤ) :
    x ∈ cayleyBall intSymmGenSet n ↔ Multiplicative.toAdd x ∈ Set.Icc (-(n : ℤ)) (n : ℤ) := by
  refine ⟨?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · induction n generalizing x with
    | zero => rw [cayleyBall_zero, Set.mem_singleton_iff]; rintro rfl; simp
    | succ n ih =>
      rw [cayleyBall_succ]; rintro ⟨y, hy, s, hs, rfl⟩
      obtain ⟨hy1, hy2⟩ := ih y hy
      have hs_bd : Multiplicative.toAdd s ∈ Set.Icc (-1 : ℤ) 1 := by
        rcases mem_intSymmGenSet_iff.mp hs with rfl | rfl | rfl <;> simp
      obtain ⟨hs1, hs2⟩ := hs_bd
      rw [toAdd_mul, Set.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
  · let a : ℤ := Multiplicative.toAdd x
    have hnat : a.natAbs ≤ n := by omega
    by_cases hnonneg : 0 ≤ a
    · have hx_eq : (Multiplicative.ofAdd (1 : ℤ)) ^ a.natAbs = x :=
        Multiplicative.toAdd.injective
          (by rw [toAdd_pow, toAdd_ofAdd, nsmul_one, Int.natAbs_of_nonneg hnonneg])
      exact hx_eq ▸ cayleyBall_mono one_mem_intSymmGenSet hnat
        (Set.pow_mem_pow (mem_intSymmGenSet_iff.mpr (Or.inl rfl)))
    · have hx_eq : (Multiplicative.ofAdd (-1 : ℤ)) ^ a.natAbs = x :=
        Multiplicative.toAdd.injective (by
          rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Int.ofNat_natAbs_of_nonpos (by omega)]
          change -a * -1 = a; ring)
      exact hx_eq ▸ cayleyBall_mono one_mem_intSymmGenSet hnat
        (Set.pow_mem_pow (mem_intSymmGenSet_iff.mpr (Or.inr (Or.inl rfl))))

/-- Exact Cayley ball growth $\gamma(n) = 2 n + 1$ of `Group.intSymmGenSet`. -/
theorem cayleyGrowth_intSymmGenSet (n : ℕ) : cayleyGrowth intSymmGenSet n = 2 * n + 1 := by
  let box : Finset (Multiplicative ℤ) :=
    (Finset.Icc (-(n : ℤ)) (n : ℤ)).map Multiplicative.ofAdd.toEmbedding
  have hball : cayleyBall intSymmGenSet n = (box : Set (Multiplicative ℤ)) := by
    ext x; rw [mem_cayleyBall_intSymmGenSet_iff, Finset.mem_coe, Finset.mem_map]
    exact ⟨fun hx ↦ ⟨Multiplicative.toAdd x, Finset.mem_Icc.mpr hx, ofAdd_toAdd x⟩,
      fun ⟨a, ha, hax⟩ ↦ hax ▸ Finset.mem_Icc.mp ha⟩
  rw [cayleyGrowth_def, ← cayleyBall_def, hball, Set.ncard_coe_finset]
  simp only [box, Finset.card_map, Int.card_Icc]; omega

/-- `Group.intSymmGenSet` has polynomial subset growth. -/
theorem hasPolynomialGrowthSet_intSymmGenSet : HasPolynomialGrowthSet intSymmGenSet := by
  refine ⟨3, by positivity, 1, zero_le_one, fun n hn ↦ ?_⟩
  rw [cayleyGrowth_intSymmGenSet, Real.rpow_one]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast; linarith

/-- `Group.intSymmGenSet` has weakly polynomial subset growth. -/
theorem hasWeaklyPolynomialGrowthSet_intSymmGenSet : HasWeaklyPolynomialGrowthSet intSymmGenSet :=
  hasPolynomialGrowthSet_intSymmGenSet.hasWeaklyPolynomialGrowthSet

/-- `Group.intSymmGenSet` does not have superpolynomial subset growth. -/
theorem not_hasSuperpolynomialGrowthSet_intSymmGenSet :
    ¬ HasSuperpolynomialGrowthSet intSymmGenSet :=
  hasSuperpolynomialGrowthSet_iff_not_hasWeaklyPolynomialGrowthSet.not.mpr
    (not_not.mpr hasWeaklyPolynomialGrowthSet_intSymmGenSet)

/-- The exponential growth rate of `Group.intSymmGenSet` equals `1`. -/
@[simp] theorem cayleyGrowthRate_intSymmGenSet : cayleyGrowthRate intSymmGenSet = 1 := by
  have hS := isFiniteSymmGenSet_intSymmGenSet
  refine le_antisymm ?_ (one_le_cayleyGrowthRate hS.finite hS.one_mem)
  by_contra! hgt
  exact not_hasSuperpolynomialGrowthSet_intSymmGenSet
    (HasExponentialGrowthSet.hasSuperpolynomialGrowthSet ⟨hS.finite, hS.one_mem, hgt⟩)

/-- `Group.intSymmGenSet` has subexponential subset growth. -/
theorem hasSubexponentialGrowthSet_intSymmGenSet : HasSubexponentialGrowthSet intSymmGenSet :=
  ⟨isFiniteSymmGenSet_intSymmGenSet.finite, isFiniteSymmGenSet_intSymmGenSet.one_mem,
    cayleyGrowthRate_intSymmGenSet.le⟩

/-- `Group.intSymmGenSet` does not have exponential subset growth. -/
theorem not_hasExponentialGrowthSet_intSymmGenSet :
    ¬ HasExponentialGrowthSet intSymmGenSet :=
  fun h ↦ h.not_hasSubexponentialGrowthSet hasSubexponentialGrowthSet_intSymmGenSet

/-- Standard finite symmetric generating set $\{1, x_0^{\pm 1}, x_1^{\pm 1}\}$ of
`FreeGroup (Fin 2)`. -/
def freeGroupFin2SymmGenSet : Set (FreeGroup (Fin 2)) := symmUnit (Set.range FreeGroup.of)

/-- Unfolding identity for `Group.freeGroupFin2SymmGenSet`. -/
theorem freeGroupFin2SymmGenSet_def :
    freeGroupFin2SymmGenSet = symmUnit (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))) := rfl

/-- Membership characterization for `Group.freeGroupFin2SymmGenSet`. -/
@[simp, grind =] theorem mem_freeGroupFin2SymmGenSet_iff {x : FreeGroup (Fin 2)} :
    x ∈ freeGroupFin2SymmGenSet ↔
      (∃ i : Fin 2, FreeGroup.of i = x) ∨ (∃ i : Fin 2, FreeGroup.of i = x⁻¹) ∨ x = 1 := by
  rw [freeGroupFin2SymmGenSet_def, mem_symmUnit_iff, Set.mem_range, Set.mem_range]

/-- `Group.freeGroupFin2SymmGenSet` satisfies `Group.IsFiniteSymmGenSet` in `FreeGroup (Fin 2)`. -/
theorem isFiniteSymmGenSet_freeGroupFin2SymmGenSet :
    IsFiniteSymmGenSet freeGroupFin2SymmGenSet := by
  refine isFiniteSymmGenSet_symmUnit (Set.finite_range FreeGroup.of) (eq_top_iff.mpr fun x _ ↦ ?_)
  exact FreeGroup.induction_on x (one_mem _) (fun i ↦ Subgroup.subset_closure ⟨i, rfl⟩)
    (fun i _ ↦ inv_mem (Subgroup.subset_closure ⟨i, rfl⟩)) (fun _ _ ↦ mul_mem)

/-- Identity membership `1 ∈ freeGroupFin2SymmGenSet`. -/
theorem one_mem_freeGroupFin2SymmGenSet :
    (1 : FreeGroup (Fin 2)) ∈ freeGroupFin2SymmGenSet :=
  isFiniteSymmGenSet_freeGroupFin2SymmGenSet.one_mem

/-- Inversion symmetry `freeGroupFin2SymmGenSet⁻¹ = freeGroupFin2SymmGenSet`. -/
@[simp] theorem inv_freeGroupFin2SymmGenSet :
    freeGroupFin2SymmGenSet⁻¹ = freeGroupFin2SymmGenSet :=
  isFiniteSymmGenSet_freeGroupFin2SymmGenSet.inv_eq_self

/-- `Group.freeGroupFin2SymmGenSet` generates `FreeGroup (Fin 2)`. -/
@[simp] theorem closure_freeGroupFin2SymmGenSet :
    Subgroup.closure freeGroupFin2SymmGenSet = ⊤ :=
  isFiniteSymmGenSet_freeGroupFin2SymmGenSet.closure_eq_top

/-- `Group.freeGroupFin2SymmGenSet` has exponential subset growth. -/
theorem hasExponentialGrowthSet_freeGroupFin2SymmGenSet :
    HasExponentialGrowthSet freeGroupFin2SymmGenSet :=
  isFiniteSymmGenSet_freeGroupFin2SymmGenSet.hasExponentialGrowthSet_iff_hasExponentialGrowth.mpr
    inferInstance

/-- `Group.freeGroupFin2SymmGenSet` has superpolynomial subset growth. -/
theorem hasSuperpolynomialGrowthSet_freeGroupFin2SymmGenSet :
    HasSuperpolynomialGrowthSet freeGroupFin2SymmGenSet :=
  hasExponentialGrowthSet_freeGroupFin2SymmGenSet.hasSuperpolynomialGrowthSet

/-- `Group.freeGroupFin2SymmGenSet` does not have subexponential subset growth. -/
theorem not_hasSubexponentialGrowthSet_freeGroupFin2SymmGenSet :
    ¬ HasSubexponentialGrowthSet freeGroupFin2SymmGenSet :=
  hasExponentialGrowthSet_freeGroupFin2SymmGenSet.not_hasSubexponentialGrowthSet

/-- `Group.freeGroupFin2SymmGenSet` does not have weakly polynomial subset growth. -/
theorem not_hasWeaklyPolynomialGrowthSet_freeGroupFin2SymmGenSet :
    ¬ HasWeaklyPolynomialGrowthSet freeGroupFin2SymmGenSet :=
  hasSuperpolynomialGrowthSet_iff_not_hasWeaklyPolynomialGrowthSet.mp
    hasSuperpolynomialGrowthSet_freeGroupFin2SymmGenSet

/-- `Group.freeGroupFin2SymmGenSet` does not have polynomial subset growth. -/
theorem not_hasPolynomialGrowthSet_freeGroupFin2SymmGenSet :
    ¬ HasPolynomialGrowthSet freeGroupFin2SymmGenSet :=
  fun h ↦ not_hasWeaklyPolynomialGrowthSet_freeGroupFin2SymmGenSet h.hasWeaklyPolynomialGrowthSet

/-- The polynomial growth degree of `Group.freeGroupFin2SymmGenSet` is `⊤`. -/
@[simp] theorem polynomialGrowthDegree_freeGroupFin2SymmGenSet :
    polynomialGrowthDegree freeGroupFin2SymmGenSet = ⊤ :=
  polynomialGrowthDegree_eq_top_iff.mpr not_hasPolynomialGrowthSet_freeGroupFin2SymmGenSet
end GrowthWitnesses

/-! ### Periodic Groups and Bounded Positive Exponent -/

section PeriodicAndBoundedExponent

/-- A group $G$ is periodic (`IsMulTorsion G`) iff $\forall g \in G,\ \exists k \ge 1,\ g^k = 1$. -/
theorem isMulTorsion_iff_forall_exists_pow_eq_one (G : Type*) [Group G] :
    IsMulTorsion G ↔ ∀ g : G, ∃ k : ℕ, 1 ≤ k ∧ g ^ k = 1 :=
  forall_congr' fun _ ↦ isOfFinOrder_iff_pow_eq_one

/-- A group $G$ has **exponent dividing** $n \ge 1$ if $g^n = 1$ for all $g \in G$. -/
def HasExponentDividing (G : Type*) [Group G] (n : ℕ) : Prop := 1 ≤ n ∧ ∀ g : G, g ^ n = 1

/-- Unfolding identity for `Group.HasExponentDividing`. -/
theorem hasExponentDividing_def (G : Type*) [Group G] (n : ℕ) :
    HasExponentDividing G n = (1 ≤ n ∧ ∀ g : G, g ^ n = 1) := rfl

/-- Characterization of `Group.HasExponentDividing`. -/
@[simp, grind =] theorem hasExponentDividing_iff {G : Type*} [Group G] {n : ℕ} :
    HasExponentDividing G n ↔ 1 ≤ n ∧ ∀ g : G, g ^ n = 1 := Iff.rfl

/-- Every group satisfying `Group.HasExponentDividing G n` is periodic (`IsMulTorsion G`). -/
theorem HasExponentDividing.isMulTorsion {G : Type*} [Group G] {n : ℕ}
    (h : HasExponentDividing G n) : IsMulTorsion G :=
  fun g ↦ isOfFinOrder_iff_pow_eq_one.mpr ⟨n, h.1, h.2 g⟩

/-- Subgroups inherit `Group.HasExponentDividing`. -/
theorem HasExponentDividing.subgroup {G : Type*} [Group G] {n : ℕ}
    (h : HasExponentDividing G n) (H : Subgroup G) : HasExponentDividing H n :=
  ⟨h.1, fun x ↦ Subtype.ext (by simpa using h.2 x.val)⟩

/-- Surjective homomorphic images inherit `Group.HasExponentDividing`. -/
theorem HasExponentDividing.of_surjective {G Q : Type*} [Group G] [Group Q] {n : ℕ}
    (h : HasExponentDividing G n) (φ : G →* Q) (hφ : Function.Surjective φ) :
    HasExponentDividing Q n := by
  refine ⟨h.1, fun y ↦ ?_⟩; obtain ⟨x, rfl⟩ := hφ y; rw [← map_pow, h.2 x, map_one]

/-- Quotient groups inherit `Group.HasExponentDividing`. -/
theorem HasExponentDividing.quotient {G : Type*} [Group G] {n : ℕ}
    (h : HasExponentDividing G n) (N : Subgroup G) [N.Normal] :
    HasExponentDividing (G ⧸ N) n :=
  h.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- For $n \ge 1$, `Group.HasExponentDividing G n` agrees with `Monoid.exponent G ∣ n`. -/
theorem hasExponentDividing_iff_exponent_dvd (G : Type*) [Group G] {n : ℕ} (hn : 1 ≤ n) :
    HasExponentDividing G n ↔ Monoid.exponent G ∣ n := by
  rw [hasExponentDividing_iff, Monoid.exponent_dvd_iff_forall_pow_eq_one]
  exact ⟨And.right, fun h ↦ ⟨hn, h⟩⟩

/-- Positive `[Nontrivial]` witness: `Multiplicative (ZMod 2)` has exponent dividing $2$. -/
theorem hasExponentDividing_two_zmod_two :
    HasExponentDividing (Multiplicative (ZMod 2)) 2 := by
  have h2 : ∀ a : ZMod 2, 2 • a = 0 := by decide
  exact ⟨by decide, fun x ↦ Multiplicative.toAdd.injective (by simpa using h2 x.toAdd)⟩

/-- Negative `[Nontrivial]` witness: `Multiplicative ℤ` is not periodic. -/
theorem not_isMulTorsion_multiplicative_int : ¬ IsMulTorsion (Multiplicative ℤ) := fun h ↦ by
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (h (Multiplicative.ofAdd 1))
  have h0 : (k : ℤ) = 0 := by simpa [toAdd_pow] using congrArg Multiplicative.toAdd hpow
  omega

/-- Negative `[Nontrivial]` witness: `Multiplicative ℤ` does not satisfy
`Group.HasExponentDividing`. -/
theorem not_hasExponentDividing_multiplicative_int (n : ℕ) :
    ¬ HasExponentDividing (Multiplicative ℤ) n :=
  fun h ↦ not_isMulTorsion_multiplicative_int h.isMulTorsion
end PeriodicAndBoundedExponent

end Group

/-! ### Free Burnside Groups $B(m, n)$ -/

/-- The free Burnside group $B(m, n) = F_m / \langle\!\langle w^n : w \in F_m \rangle\!\rangle$ of
rank $m$ and exponent $n$. -/
def FreeBurnsideGroup (m n : ℕ) : Type :=
  FreeGroup (Fin m) ⧸ Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin m)}

namespace FreeBurnsideGroup

/-- Group structure on `FreeBurnsideGroup m n`. -/
instance instGroup (m n : ℕ) : Group (FreeBurnsideGroup m n) := QuotientGroup.Quotient.group _

/-- Canonical surjective quotient homomorphism $F_m \twoheadrightarrow B(m, n)$. -/
def mk (m n : ℕ) : FreeGroup (Fin m) →* FreeBurnsideGroup m n :=
  QuotientGroup.mk' (Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin m)})

/-- Unfolding identity for `FreeBurnsideGroup.mk`. -/
theorem mk_def (m n : ℕ) :
    mk m n = QuotientGroup.mk' (Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin m)}) := rfl

/-- Surjectivity of `FreeBurnsideGroup.mk`. -/
theorem mk_surjective (m n : ℕ) : Function.Surjective (mk m n) := QuotientGroup.mk'_surjective _

/-- The $i$-th canonical Burnside generator $x_i \in B(m, n)$ for $i \in \mathrm{Fin}\ m$. -/
def of {m n : ℕ} (i : Fin m) : FreeBurnsideGroup m n := mk m n (FreeGroup.of i)

/-- Unfolding identity for `FreeBurnsideGroup.of`. -/
theorem of_def {m n : ℕ} (i : Fin m) : of i = mk m n (FreeGroup.of i) := rfl

/-- Every element $x \in B(m, n)$ satisfies the Burnside law $x^n = 1$. -/
theorem pow_eq_one (m n : ℕ) (x : FreeBurnsideGroup m n) : x ^ n = 1 := by
  obtain ⟨w, rfl⟩ := mk_surjective m n x; rw [← map_pow, mk_def]
  exact (QuotientGroup.eq_one_iff (w ^ n)).mpr (Subgroup.subset_normalClosure ⟨w, rfl⟩)

/-- For $n \ge 1$, `FreeBurnsideGroup m n` has exponent dividing $n$. -/
theorem hasExponentDividing (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Group.HasExponentDividing (FreeBurnsideGroup m n) n := ⟨hn, pow_eq_one m n⟩

/-- Universal homomorphism out of `FreeBurnsideGroup m n` into any group $Q$ with $y^n = 1$. -/
def lift {m n : ℕ} {Q : Type*} [Group Q] (f : Fin m → Q) (hf : ∀ y : Q, y ^ n = 1) :
    FreeBurnsideGroup m n →* Q :=
  QuotientGroup.lift (Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin m)}) (FreeGroup.lift f)
    (fun _ hx ↦ Subgroup.normalClosure_le_normal
      (by rintro _ ⟨w, rfl⟩; simp [MonoidHom.mem_ker, map_pow, hf]) hx)

/-- Unfolding identity for `FreeBurnsideGroup.lift`. -/
theorem lift_def {m n : ℕ} {Q : Type*} [Group Q] (f : Fin m → Q) (hf : ∀ y : Q, y ^ n = 1) :
    lift f hf = QuotientGroup.lift (Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin m)})
      (FreeGroup.lift f) (fun _ hx ↦ Subgroup.normalClosure_le_normal
        (by rintro _ ⟨w, rfl⟩; simp [MonoidHom.mem_ker, map_pow, hf]) hx) := rfl

/-- Precomposing `FreeBurnsideGroup.lift` with `FreeBurnsideGroup.mk` recovers `FreeGroup.lift`. -/
@[simp, grind =] theorem lift_comp_mk {m n : ℕ} {Q : Type*} [Group Q] (f : Fin m → Q)
    (hf : ∀ y : Q, y ^ n = 1) : (lift f hf).comp (mk m n) = FreeGroup.lift f :=
  MonoidHom.ext fun _ ↦ rfl

/-- Evaluation of `FreeBurnsideGroup.lift` on images of `FreeBurnsideGroup.mk`. -/
@[simp, grind =] theorem lift_mk {m n : ℕ} {Q : Type*} [Group Q] (f : Fin m → Q)
    (hf : ∀ y : Q, y ^ n = 1) (w : FreeGroup (Fin m)) : lift f hf (mk m n w) = FreeGroup.lift f w :=
  rfl

/-- Evaluation of `FreeBurnsideGroup.lift` on canonical generators `FreeBurnsideGroup.of`. -/
@[simp, grind =] theorem lift_of {m n : ℕ} {Q : Type*} [Group Q] (f : Fin m → Q)
    (hf : ∀ y : Q, y ^ n = 1) (i : Fin m) : lift f hf (of i) = f i := by simp [of_def]

/-- Homomorphisms out of `FreeBurnsideGroup m n` are determined by `FreeBurnsideGroup.of`. -/
theorem hom_ext {m n : ℕ} {Q : Type*} [Group Q] {φ ψ : FreeBurnsideGroup m n →* Q}
    (h : ∀ i : Fin m, φ (of i) = ψ (of i)) : φ = ψ := by
  ext x; obtain ⟨w, rfl⟩ := mk_surjective m n x
  refine FreeGroup.induction_on w (by simp) (fun i ↦ h i)
    (fun i _ ↦ by simpa only [map_inv, of_def] using congrArg Inv.inv (h i))
    (fun _ _ hu hv ↦ by simp [map_mul, hu, hv])

/-- Universal property bijection `(FreeBurnsideGroup m n →* Q) ≃ (Fin m → Q)` when $y^n = 1$. -/
def homEquiv {m n : ℕ} {Q : Type*} [Group Q] (hf : ∀ y : Q, y ^ n = 1) :
    (FreeBurnsideGroup m n →* Q) ≃ (Fin m → Q) where
  toFun φ i := φ (of i)
  invFun f := lift f hf
  left_inv φ := hom_ext fun i ↦ lift_of (fun j ↦ φ (of j)) hf i
  right_inv f := funext fun i ↦ lift_of f hf i

/-- Unfolding identity for `FreeBurnsideGroup.homEquiv`. -/
theorem homEquiv_def (m : ℕ) {n : ℕ} {Q : Type*} [Group Q] (hf : ∀ y : Q, y ^ n = 1) :
    homEquiv (m := m) hf =
      ({ toFun := fun φ i ↦ φ (of i)
         invFun := fun f ↦ lift f hf
         left_inv := fun φ ↦ hom_ext fun i ↦ lift_of (fun j ↦ φ (of j)) hf i
         right_inv := fun f ↦ funext fun i ↦ lift_of f hf i } :
        (FreeBurnsideGroup m n →* Q) ≃ (Fin m → Q)) := rfl

/-- Evaluation of `FreeBurnsideGroup.homEquiv` on a homomorphism restricts it to `of`. -/
@[simp, grind =] theorem homEquiv_apply {m n : ℕ} {Q : Type*} [Group Q] (hf : ∀ y : Q, y ^ n = 1)
    (φ : FreeBurnsideGroup m n →* Q) (i : Fin m) : homEquiv hf φ i = φ (of i) := rfl

/-- The inverse of `FreeBurnsideGroup.homEquiv` is `FreeBurnsideGroup.lift`. -/
@[simp, grind =] theorem homEquiv_symm_apply {m n : ℕ} {Q : Type*} [Group Q]
    (hf : ∀ y : Q, y ^ n = 1) (f : Fin m → Q) : (homEquiv hf).symm f = lift f hf := rfl

/-- Every free Burnside group $B(m, n)$ is finitely generated by `of 0, ..., of (m - 1)`. -/
instance instFG (m n : ℕ) : Group.FG (FreeBurnsideGroup m n) := by
  classical
  let S : Finset (FreeBurnsideGroup m n) := Finset.univ.image of
  refine Group.fg_iff'.mpr ⟨S.card, S, rfl, top_unique fun x _ ↦ ?_⟩
  obtain ⟨w, rfl⟩ := mk_surjective m n x
  refine FreeGroup.induction_on w (one_mem _) (fun i ↦ Subgroup.subset_closure ?_)
    (fun i _ ↦ ?_) (fun _ _ hx hy ↦ mul_mem hx hy)
  · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem of (Finset.mem_univ i))
  · rw [map_inv]
    exact inv_mem (Subgroup.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem of (Finset.mem_univ i))))

/-- For $m \ge 1$ and $n \ge 2$, `FreeBurnsideGroup m n` is nontrivial via surjection to
$\mathbb{Z} / n \mathbb{Z}$. -/
instance instNontrivial {m n : ℕ} [NeZero m] [Fact (1 < n)] :
    Nontrivial (FreeBurnsideGroup m n) := by
  have hp : ∀ y : Multiplicative (ZMod n), y ^ n = 1 :=
    fun y ↦ Multiplicative.toAdd.injective (by simp)
  let φ : FreeBurnsideGroup m n →* Multiplicative (ZMod n) :=
    lift (fun _ ↦ Multiplicative.ofAdd (1 : ZMod n)) hp
  refine ⟨1, of ⟨0, NeZero.pos m⟩, fun h ↦ ?_⟩
  have h1 := congrArg (Multiplicative.toAdd ∘ φ) h
  simp only [Function.comp_apply, map_one, toAdd_one, φ, lift_of, toAdd_ofAdd] at h1
  exact zero_ne_one h1

/-- Concrete unconditional `[Nontrivial]` witness: $B(1, 2)$ is nontrivial. -/
theorem nontrivial_freeBurnsideGroup_one_two : Nontrivial (FreeBurnsideGroup 1 2) := by
  have : Fact (1 < 2) := ⟨by decide⟩; infer_instance

end FreeBurnsideGroup
