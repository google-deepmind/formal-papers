module

public import PaperLib.RingTheory.OreLocalization.Basic
public import PaperLib.RingTheory.OreLocalization.UniformDimension
public import Mathlib.Algebra.FreeAlgebra

import Mathlib.RingTheory.Noetherian.Basic

/-!
# Left Ore Domains and the Goldie Division Ring of Fractions

This module develops the theory of left Ore domains (`IsLeftOreDomain`), their module-theoretic and
lattice-theoretic characterizations via Goldie uniform dimension and uniform left regular modules,
Goldie's left Ore theorem for left Noetherian domains, preservation of the left Ore domain property
under denominator-clearing extensions and Ore localizations, canonical `OreLocalization.OreSet`
structures on the regular submonoid $R^0$, and the classical left quotient ring (`GoldieQuotient`),
specializing on left Ore domains to the Goldie division ring of fractions.

## Main declarations

- `IsLeftOreDomain`, `isLeftOreDomain_def`, `isLeftOreDomain_iff`, `isLeftOreDomain_tfae`:
  left Ore domain predicate and six-way characterization via principal left ideals,
  `Module.IsUniform`, `Ring.leftUniformDim`, and `Module.HasFiniteGoldieDim`.
- `Ring.leftUniformDim_eq_one_or_top`, `IsNoetherianRing.isLeftOreDomain`: uniform dimension
  dichotomy $\mathrm{ludim}(R) \in \{1, \top\}$ and Goldie's left Ore theorem.
- `IsLeftOreDomain.of_exists_mul_mem_range`, `OreLocalization.oreDiv_eq_zero_iff`,
  `OreLocalization.isLeftOreDomain`, `Int.instIsLeftOreDomain`,
  `not_isLeftOreDomain_monoidAlgebra_freeMonoid_bool`, `not_isLeftOreDomain_freeAlgebra_bool`:
  denominator-clearing extensions, Ore localizations, and concrete positive/negative witnesses.
- `Submodule.spanRange`, `OreLocalization.exists_ore_of_sum_range`,
  `IsLeftOreDomain.oreSetNonZeroDivisors`, `oreSetOfIsNoetherianDomain`,
  `oreSetOpOfIsRightNoetherianDomain`: ascending span chains, right-cancellation descent, and
  canonical `OreLocalization.OreSet` structures on $R^0$ and $(R^{\mathrm{op}})^0$.
- `GoldieQuotient`, `GoldieQuotient.isLeftOreLocalization_numeratorRingHom`,
  `GoldieQuotient.numeratorRingHom_injective`, `GoldieQuotient.numeratorRingHom_mul_oreDiv`,
  `GoldieQuotient.oreDiv_eq_zero_iff`, `GoldieQuotient.oreDiv_one_eq_zero_iff`,
  `GoldieQuotient.numeratorRingHom_coe_ne_zero`, `GoldieQuotient.leftUniformDim_eq_one`:
  classical left quotient ring $Q(R) = R[(R^0)^{-1}]$, fraction cancellation, division ring
  structure, uniformity, and center properties.
-/

@[expose] public section

open scoped nonZeroDivisors

section LeftOreDomainBasic

/-- A semiring $R$ is a **left Ore domain** (`IsLeftOreDomain`) if $R$ is a domain (`IsDomain`) and
any two nonzero elements $a, b \in R$ admit nonzero left multipliers $r, s \in R$ such that
$r a = s b$. -/
class IsLeftOreDomain (R : Type*) [Semiring R] : Prop extends IsDomain R where
  /-- Any two nonzero elements admit nonzero left multipliers yielding a common left multiple. -/
  exists_mul_eq : ∀ ⦃a b : R⦄, a ≠ 0 → b ≠ 0 → ∃ r s : R, r ≠ 0 ∧ s ≠ 0 ∧ r * a = s * b

/-- Definitional equation for `IsLeftOreDomain`. -/
theorem isLeftOreDomain_def (R : Type*) [Semiring R] :
    IsLeftOreDomain R =
      (IsDomain R ∧ ∀ ⦃a b : R⦄, a ≠ 0 → b ≠ 0 → ∃ r s : R, r ≠ 0 ∧ s ≠ 0 ∧ r * a = s * b) :=
  propext ⟨fun h ↦ ⟨h.toIsDomain, h.exists_mul_eq⟩, fun ⟨hd, he⟩ ↦ { hd with exists_mul_eq := he }⟩

/-- Characterization of `IsLeftOreDomain` as `IsDomain` together with common nonzero left
multiples. -/
@[grind =]
theorem isLeftOreDomain_iff {R : Type*} [Semiring R] :
    IsLeftOreDomain R ↔
      IsDomain R ∧ ∀ ⦃a b : R⦄, a ≠ 0 → b ≠ 0 → ∃ r s : R, r ≠ 0 ∧ s ≠ 0 ∧ r * a = s * b :=
  ⟨fun h ↦ ⟨h.toIsDomain, h.exists_mul_eq⟩, fun ⟨hd, he⟩ ↦ { hd with exists_mul_eq := he }⟩

/-- On a domain $R$, `IsLeftOreDomain` holds if and only if any two nonzero elements admit nonzero
left multipliers with equal common left multiple. -/
theorem isLeftOreDomain_iff_exists_mul_eq {R : Type*} [Semiring R] [IsDomain R] :
    IsLeftOreDomain R ↔
      ∀ ⦃a b : R⦄, a ≠ 0 → b ≠ 0 → ∃ r s : R, r ≠ 0 ∧ s ≠ 0 ∧ r * a = s * b :=
  ⟨fun h ↦ h.exists_mul_eq, fun he ↦ { exists_mul_eq := he }⟩

/-- Dot-notation projection from `IsLeftOreDomain` to `IsDomain`. -/
theorem IsLeftOreDomain.isDomain {R : Type*} [Semiring R] (h : IsLeftOreDomain R) : IsDomain R :=
  h.toIsDomain

/-- Every commutative domain is a left Ore domain. -/
theorem IsLeftOreDomain.of_commSemiring {R : Type*} [CommSemiring R] [IsDomain R] :
    IsLeftOreDomain R where
  exists_mul_eq _ _ ha hb := ⟨_, _, hb, ha, mul_comm _ _⟩

/-- Every division ring is a left Ore domain. -/
theorem IsLeftOreDomain.of_divisionRing {D : Type*} [DivisionRing D] : IsLeftOreDomain D where
  exists_mul_eq a b ha hb :=
    ⟨a⁻¹, b⁻¹, inv_ne_zero ha, inv_ne_zero hb, by rw [inv_mul_cancel₀ ha, inv_mul_cancel₀ hb]⟩

/-- A ring equivalence $R \simeq+* S$ transfers `IsLeftOreDomain` from $R$ to $S$. -/
theorem RingEquiv.isLeftOreDomain {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    (h : IsLeftOreDomain R) : IsLeftOreDomain S := by
  have : IsDomain R := h.toIsDomain
  have : IsDomain S := e.symm.isDomain R
  refine isLeftOreDomain_iff_exists_mul_eq.mpr fun a b ha hb ↦ ?_
  have ha' : e.symm a ≠ 0 := by simpa using ha
  have hb' : e.symm b ≠ 0 := by simpa using hb
  rcases h.exists_mul_eq ha' hb' with ⟨r, s, hr, hs, hrs⟩
  refine ⟨e r, e s, by simpa using hr, by simpa using hs, ?_⟩
  have hmul := congr_arg e hrs
  rwa [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply] at hmul

/-- A ring equivalence $R \simeq+* S$ preserves and reflects `IsLeftOreDomain`. -/
theorem RingEquiv.isLeftOreDomain_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    IsLeftOreDomain R ↔ IsLeftOreDomain S :=
  ⟨e.isLeftOreDomain, e.symm.isLeftOreDomain⟩

end LeftOreDomainBasic

section SpanRange

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The ascending chain `Submodule.spanRange` of submodules generated by the first $n$ terms of a
sequence $g : \mathbb{N} \to M$. -/
def Submodule.spanRange (g : ℕ → M) : ℕ → Submodule R M
  | 0 => ⊥
  | n + 1 => Submodule.span R {g n} ⊔ Submodule.spanRange g n

/-- Definitional unfolding of `Submodule.spanRange`. -/
theorem Submodule.spanRange_def (g : ℕ → M) (n : ℕ) :
    Submodule.spanRange (R := R) g n =
      Nat.rec ⊥ (fun k acc ↦ Submodule.span R {g k} ⊔ acc) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Submodule.spanRange, ih]

/-- At index $0$, `Submodule.spanRange` is $\bot$. -/
@[simp, grind =]
theorem Submodule.spanRange_zero (g : ℕ → M) : Submodule.spanRange (R := R) g 0 = ⊥ := rfl

/-- At index $n + 1$, `Submodule.spanRange` adjoins $R \cdot g(n)$ to stage $n$. -/
@[simp, grind =]
theorem Submodule.spanRange_succ (g : ℕ → M) (n : ℕ) :
    Submodule.spanRange (R := R) g (n + 1) =
      Submodule.span R {g n} ⊔ Submodule.spanRange g n :=
  rfl

/-- Identification of `Submodule.spanRange` with $\bigsqcup_{i < n} R \cdot g(i)$. -/
theorem Submodule.spanRange_eq_biSup (g : ℕ → M) (n : ℕ) :
    Submodule.spanRange (R := R) g n = ⨆ i < n, Submodule.span R {g i} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Submodule.spanRange_succ, ih]
    refine le_antisymm (sup_le ?_ ?_) (iSup₂_le fun i hi ↦ ?_)
    · exact le_iSup₂ (f := fun i (_ : i < n + 1) ↦ Submodule.span R {g i}) n (Nat.lt_succ_self n)
    · exact iSup₂_le fun i hi ↦
        le_iSup₂ (f := fun j (_ : j < n + 1) ↦ Submodule.span R {g j}) i (Nat.lt_succ_of_lt hi)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact le_sup_of_le_right
          (le_iSup₂ (f := fun j (_ : j < n) ↦ Submodule.span R {g j}) i hlt)
      · exact le_sup_left

/-- The chain `Submodule.spanRange` is monotone in the cutoff index. -/
theorem Submodule.spanRange_mono (g : ℕ → M) : Monotone (Submodule.spanRange (R := R) g) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_right

/-- The $n$-th generator $g(n)$ belongs to `Submodule.spanRange` at stage $n + 1$. -/
theorem Submodule.self_mem_spanRange_succ (g : ℕ → M) (n : ℕ) :
    g n ∈ Submodule.spanRange (R := R) g (n + 1) :=
  Submodule.mem_sup_left (Submodule.mem_span_singleton_self (g n))

/-- Every element of `Submodule.spanRange` at index $n$ expands as a finite $R$-linear combination
$\sum_{i < n} c_i \cdot g(i)$. -/
theorem Submodule.exists_sum_range_of_mem_spanRange (g : ℕ → M) :
    ∀ (n : ℕ) {x : M},
      x ∈ Submodule.spanRange (R := R) g n → ∃ c : ℕ → R, x = ∑ i ∈ Finset.range n, c i • g i
  | 0, x, hx => ⟨0, by simp [(Submodule.mem_bot R).mp hx]⟩
  | n + 1, x, hx => by
    classical
    rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
    rcases Submodule.exists_sum_range_of_mem_spanRange g n hz with ⟨c, rfl⟩
    refine ⟨fun i ↦ if i = n then r else c i, ?_⟩
    rw [Finset.sum_range_succ, add_comm (r • g n)]
    simp only [↓reduceIte]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_range.mp hi).ne]

end SpanRange

section LeftOreDomainCharacterizations

section SemiringDomain

variable {R : Type*} [Semiring R] [IsDomain R]

/-- A domain $R$ is a left Ore domain if and only if for all nonzero elements $a, b \in R$, the
principal left ideals $R a$ and $R b$ are not disjoint. -/
theorem isLeftOreDomain_iff_not_disjoint_span_singleton :
    IsLeftOreDomain R ↔
      ∀ a b : R, a ≠ 0 → b ≠ 0 → ¬ Disjoint (Submodule.span R {a}) (Submodule.span R {b}) := by
  rw [isLeftOreDomain_iff_exists_mul_eq]
  refine ⟨fun hore a b ha hb ↦ ?_, fun h a b ha hb ↦ ?_⟩
  · rw [disjoint_iff, ← Ne, Submodule.ne_bot_iff]
    rcases hore ha hb with ⟨r, s, hr, _, hrs⟩
    refine ⟨r * a, ⟨Submodule.mem_span_singleton.mpr ⟨r, rfl⟩, ?_⟩, mul_ne_zero hr ha⟩
    rw [hrs]
    exact Submodule.mem_span_singleton.mpr ⟨s, rfl⟩
  · have hne : Submodule.span R {a} ⊓ Submodule.span R {b} ≠ ⊥ := mt disjoint_iff.mpr (h a b ha hb)
    rcases (Submodule.ne_bot_iff _).mp hne with ⟨z, ⟨hza, hzb⟩, hz0⟩
    rcases Submodule.mem_span_singleton.mp hza with ⟨r, rfl⟩
    rcases Submodule.mem_span_singleton.mp hzb with ⟨s, hs⟩
    change r * a ≠ 0 at hz0
    change s * b = r * a at hs
    exact ⟨r, s, left_ne_zero_of_mul hz0, left_ne_zero_of_mul (hs.symm ▸ hz0), hs.symm⟩

/-- A domain $R$ is a left Ore domain if and only if for all nonzero elements $a, b \in R$, the
principal left ideals $R a$ and $R b$ have nonzero intersection. -/
theorem isLeftOreDomain_iff_span_singleton_inf_ne_bot :
    IsLeftOreDomain R ↔
      ∀ a b : R, a ≠ 0 → b ≠ 0 → Submodule.span R {a} ⊓ Submodule.span R {b} ≠ ⊥ := by
  simp_rw [isLeftOreDomain_iff_not_disjoint_span_singleton, disjoint_iff]

/-- For any domain $R$, the left regular module ${}_R R$ is uniform (`Module.IsUniform`) if and
only if $R$ is a left Ore domain (`IsLeftOreDomain`). -/
theorem isUniform_self_iff_isLeftOreDomain : Module.IsUniform R R ↔ IsLeftOreDomain R := by
  rw [Module.isUniform_iff_not_disjoint, isLeftOreDomain_iff_not_disjoint_span_singleton]
  constructor
  · rintro ⟨_, hunif⟩ a b ha hb
    exact hunif
      ((Submodule.ne_bot_iff _).mpr ⟨a, Submodule.mem_span_singleton_self a, ha⟩)
      ((Submodule.ne_bot_iff _).mpr ⟨b, Submodule.mem_span_singleton_self b, hb⟩)
  · intro hore
    refine ⟨inferInstance, fun I J hI hJ hdisj ↦ ?_⟩
    obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
    obtain ⟨b, hbJ, hb0⟩ := (Submodule.ne_bot_iff J).mp hJ
    exact hore a b ha0 hb0 (hdisj.mono
      ((Submodule.span_singleton_le_iff_mem a I).mpr haI)
      ((Submodule.span_singleton_le_iff_mem b J).mpr hbJ))

/-- For any domain $R$, the left uniform dimension $\mathrm{ludim}(R)$ equals $1$ if and only if
$R$ is a left Ore domain (`IsLeftOreDomain`). -/
theorem Ring.leftUniformDim_eq_one_iff_isLeftOreDomain :
    Ring.leftUniformDim R = 1 ↔ IsLeftOreDomain R := by
  rw [Ring.leftUniformDim_def, Module.uniformDim_eq_one_iff, isUniform_self_iff_isLeftOreDomain]

end SemiringDomain

section LeftOreDomainProjections

variable {R : Type*} [Semiring R]

/-- The left regular module ${}_R R$ of any left Ore domain is uniform (`Module.IsUniform`). -/
theorem IsLeftOreDomain.isUniform (h : IsLeftOreDomain R) : Module.IsUniform R R := by
  have : IsDomain R := h.toIsDomain
  exact isUniform_self_iff_isLeftOreDomain.mpr h

/-- Every left Ore domain has left uniform dimension $\mathrm{ludim}(R) = 1$. -/
theorem IsLeftOreDomain.leftUniformDim_eq_one (h : IsLeftOreDomain R) :
    Ring.leftUniformDim R = 1 := by
  have : IsDomain R := h.toIsDomain
  exact Ring.leftUniformDim_eq_one_iff_isLeftOreDomain.mpr h

/-- Every left Ore domain has finite Goldie dimension (`Module.HasFiniteGoldieDim`) as a left
module over itself. -/
theorem IsLeftOreDomain.hasFiniteGoldieDim (h : IsLeftOreDomain R) :
    Module.HasFiniteGoldieDim R R := by
  apply Module.hasFiniteGoldieDim_of_uniformDim_lt_top
  rw [← Ring.leftUniformDim_def, h.leftUniformDim_eq_one]
  exact ENat.one_lt_top

end LeftOreDomainProjections

/-- In a ring without zero divisors, if $a, b \in R$ with $b \ne 0$ satisfy
$\forall r, s \in R,\; r a = s b \to r = 0$, then for every $n \in \mathbb{N}$ and every sequence
$c : \mathbb{N} \to R$, $\sum_{k=0}^n c_k b a^k = 0$ forces $c_k = 0$ for all $k \le n$. -/
theorem eq_zero_of_sum_mul_pow_eq_zero {R : Type*} [Ring R] [NoZeroDivisors R] {a b : R}
    (hb : b ≠ 0) (hore : ∀ r s : R, r * a = s * b → r = 0) :
    ∀ (n : ℕ) (c : ℕ → R),
      ∑ k ∈ Finset.range (n + 1), c k * (b * a ^ k) = 0 → ∀ k ≤ n, c k = 0 := by
  intro n
  induction n with
  | zero =>
    intro c hsum k hk
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simpa [hb] using hsum
  | succ n ih =>
    intro c hsum k hk
    rw [Finset.sum_range_succ'] at hsum
    simp only [pow_zero, mul_one] at hsum
    have hfactor :
        (∑ j ∈ Finset.range (n + 1), c (j + 1) * (b * a ^ j)) * a = (-c 0) * b := by
      rw [Finset.sum_mul]
      have hcongr :
          ∑ j ∈ Finset.range (n + 1), c (j + 1) * (b * a ^ j) * a =
            ∑ j ∈ Finset.range (n + 1), c (j + 1) * (b * a ^ (j + 1)) :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [pow_succ, mul_assoc]
      rw [hcongr]
      simpa [neg_mul] using eq_neg_of_add_eq_zero_left hsum
    have hsum_zero : ∑ j ∈ Finset.range (n + 1), c (j + 1) * (b * a ^ j) = 0 :=
      hore _ (-c 0) hfactor
    have hc0 : c 0 = 0 := by
      rw [hsum_zero, zero_mul] at hfactor
      exact neg_eq_zero.mp ((mul_eq_zero.mp hfactor.symm).resolve_right hb)
    rcases k with _ | j
    · exact hc0
    · exact ih (fun j ↦ c (j + 1)) hsum_zero j (Nat.succ_le_succ_iff.mp hk)

section RingDomain

variable {R : Type*} [Ring R] [IsDomain R]

/-- For any domain $R$, the left regular module ${}_R R$ has finite Goldie dimension
(`Module.HasFiniteGoldieDim`) if and only if $R$ is a left Ore domain (`IsLeftOreDomain`). -/
theorem hasFiniteGoldieDim_self_iff_isLeftOreDomain :
    Module.HasFiniteGoldieDim R R ↔ IsLeftOreDomain R := by
  refine ⟨fun hfin ↦ ?_, IsLeftOreDomain.hasFiniteGoldieDim⟩
  by_contra hnot
  rw [isLeftOreDomain_iff_exists_mul_eq] at hnot
  push Not at hnot
  rcases hnot with ⟨a, b, ha, hb, hore⟩
  have hore' : ∀ r s : R, r * a = s * b → r = 0 := fun r s hrs ↦ by
    by_contra hr0
    exact hore r s hr0 (fun hs0 ↦ mul_ne_zero hr0 ha (by simpa [hs0] using hrs)) hrs
  let g : ℕ → R := fun k ↦ b * a ^ k
  rw [Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot] at hfin
  refine hfin ⟨fun k ↦ Submodule.span R {g k}, fun k ↦ ?_, fun n ↦ ?_⟩
  · exact (Submodule.ne_bot_iff _).mpr
      ⟨g k, Submodule.mem_span_singleton_self _, mul_ne_zero hb (pow_ne_zero _ ha)⟩
  · rw [eq_bot_iff, ← Submodule.spanRange_eq_biSup]
    rintro x ⟨hxn, hxlt⟩
    rcases Submodule.mem_span_singleton.mp hxn with ⟨rn, rfl⟩
    rcases Submodule.exists_sum_range_of_mem_spanRange g n hxlt with ⟨c₀, hc₀⟩
    classical
    let c : ℕ → R := fun k ↦ if k < n then c₀ k else if k = n then -rn else 0
    have hcsum : ∑ k ∈ Finset.range (n + 1), c k * g k = 0 := by
      rw [Finset.sum_range_succ]
      have hcongr : ∑ k ∈ Finset.range n, c k * g k = ∑ k ∈ Finset.range n, c₀ k • g k :=
        Finset.sum_congr rfl fun k hk ↦ by simp [c, Finset.mem_range.mp hk, smul_eq_mul]
      rw [hcongr, ← hc₀]
      simp [c, smul_eq_mul]
    have hcn0 : c n = 0 := eq_zero_of_sum_mul_pow_eq_zero hb hore' n c hcsum n le_rfl
    have hrn0 : rn = 0 := by simpa [c] using hcn0
    simp [hrn0]

variable (R) in
/-- For a domain $R$, the following conditions are equivalent:
1. $R$ is a left Ore domain (`IsLeftOreDomain`);
2. for all nonzero $a, b \in R$, the principal left ideals $R a$ and $R b$ are not disjoint;
3. for all nonzero $a, b \in R$, $R a \sqcap R b \ne \bot$;
4. the left regular module ${}_R R$ is uniform (`Module.IsUniform`);
5. $\mathrm{ludim}(R) = 1$;
6. ${}_R R$ has finite Goldie dimension (`Module.HasFiniteGoldieDim`). -/
theorem isLeftOreDomain_tfae :
    List.TFAE
      [IsLeftOreDomain R,
       ∀ a b : R, a ≠ 0 → b ≠ 0 →
         ¬ Disjoint (Submodule.span R {a}) (Submodule.span R {b}),
       ∀ a b : R, a ≠ 0 → b ≠ 0 →
         Submodule.span R {a} ⊓ Submodule.span R {b} ≠ ⊥,
       Module.IsUniform R R,
       Ring.leftUniformDim R = 1,
       Module.HasFiniteGoldieDim R R] := by
  tfae_have 1 ↔ 2 := isLeftOreDomain_iff_not_disjoint_span_singleton
  tfae_have 1 ↔ 3 := isLeftOreDomain_iff_span_singleton_inf_ne_bot
  tfae_have 4 ↔ 1 := isUniform_self_iff_isLeftOreDomain
  tfae_have 5 ↔ 1 := Ring.leftUniformDim_eq_one_iff_isLeftOreDomain
  tfae_have 6 ↔ 1 := hasFiniteGoldieDim_self_iff_isLeftOreDomain
  tfae_finish

/-- If $R$ is a domain that is not a left Ore domain, then for every $n \in \mathbb{N}$ the left
regular module ${}_R R$ admits a supremum-independent family of $n$ nonzero left ideals. -/
theorem hasIndependentSubmodulesOfCard_of_not_isLeftOreDomain (h : ¬ IsLeftOreDomain R) (n : ℕ) :
    Module.HasIndependentSubmodulesOfCard R R n := by
  have hinf : ∃ f : ℕ → Submodule R R, (∀ n, f n ≠ ⊥) ∧ iSupIndep f := by
    by_contra hnot
    exact h (hasFiniteGoldieDim_self_iff_isLeftOreDomain.mp
      (Module.hasFiniteGoldieDim_iff.mpr hnot))
  rcases hinf with ⟨f, hf_ne, hf_ind⟩
  exact Module.hasIndependentSubmodulesOfCard_iff.mpr
    ⟨fun i ↦ f i.val, fun i ↦ hf_ne i.val, hf_ind.comp Fin.val_injective⟩

/-- If $R$ is a domain that is not a left Ore domain, then $\mathrm{ludim}(R) = \top$. -/
theorem Ring.leftUniformDim_eq_top_of_not_isLeftOreDomain (h : ¬ IsLeftOreDomain R) :
    Ring.leftUniformDim R = ⊤ := by
  by_contra hne
  rcases ENat.ne_top_iff_exists.mp hne with ⟨k, hk⟩
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ Ring.leftUniformDim R := by
    rw [Ring.leftUniformDim_def]
    exact Module.le_uniformDim_of_hasIndependentSubmodulesOfCard
      (hasIndependentSubmodulesOfCard_of_not_isLeftOreDomain h (k + 1))
  rw [← hk, Nat.cast_le] at hle
  omega

variable (R) in
/-- Uniform dimension dichotomy for domains: every domain $R$ satisfies either
$\mathrm{ludim}(R) = 1$ or $\mathrm{ludim}(R) = \top$. -/
theorem Ring.leftUniformDim_eq_one_or_top :
    Ring.leftUniformDim R = 1 ∨ Ring.leftUniformDim R = ⊤ := by
  by_cases h : IsLeftOreDomain R
  · exact Or.inl h.leftUniformDim_eq_one
  · exact Or.inr (Ring.leftUniformDim_eq_top_of_not_isLeftOreDomain h)

/-- **Goldie's Left Ore Theorem**: every left Noetherian domain $R$ is a left Ore domain
(`IsLeftOreDomain`). -/
theorem IsNoetherianRing.isLeftOreDomain [IsNoetherianRing R] : IsLeftOreDomain R :=
  hasFiniteGoldieDim_self_iff_isLeftOreDomain.mp Module.hasFiniteGoldieDim_of_isNoetherian

/-- Every left Noetherian domain $R$ is uniform as a left module over itself
(`Module.IsUniform`). -/
theorem IsNoetherianRing.isUniform_self [IsNoetherianRing R] : Module.IsUniform R R :=
  IsNoetherianRing.isLeftOreDomain.isUniform

/-- Every left Noetherian domain $R$ has left uniform dimension $\mathrm{ludim}(R) = 1$. -/
theorem IsNoetherianRing.leftUniformDim_eq_one [IsNoetherianRing R] : Ring.leftUniformDim R = 1 :=
  IsNoetherianRing.isLeftOreDomain.leftUniformDim_eq_one

end RingDomain

end LeftOreDomainCharacterizations

section ExtensionsAndWitnesses

/-- Let $R$ be a left Ore domain and let $f : R \to+* Q$ be an injective ring homomorphism into a
domain $Q$ such that every element $q \in Q$ clears left denominators into $\mathrm{range}(f)$
($\forall q \in Q,\; \exists s \in R \setminus \{0\},\; f(s) q \in \mathrm{range}(f)$). Then $Q$ is
a left Ore domain (`IsLeftOreDomain`). -/
theorem IsLeftOreDomain.of_exists_mul_mem_range {R Q : Type*} [Ring R] [Ring Q] [IsDomain Q]
    (hore : IsLeftOreDomain R) (f : R →+* Q) (hfinj : Function.Injective f)
    (hclear : ∀ q : Q, ∃ s : R, s ≠ 0 ∧ f s * q ∈ Set.range f) :
    IsLeftOreDomain Q := by
  have : IsDomain R := hore.toIsDomain
  refine isLeftOreDomain_iff_exists_mul_eq.mpr fun x y hx hy ↦ ?_
  rcases hclear x with ⟨s₁, hs₁, r₁, hr₁⟩
  rcases hclear y with ⟨s₂, hs₂, r₂, hr₂⟩
  have hfs₁ : f s₁ ≠ 0 := fun h0 ↦ hs₁ (hfinj (by simpa using h0))
  have hfs₂ : f s₂ ≠ 0 := fun h0 ↦ hs₂ (hfinj (by simpa using h0))
  have hr₁0 : r₁ ≠ 0 := fun hr0 ↦ mul_ne_zero hfs₁ hx (by simpa [hr0] using hr₁.symm)
  have hr₂0 : r₂ ≠ 0 := fun hr0 ↦ mul_ne_zero hfs₂ hy (by simpa [hr0] using hr₂.symm)
  rcases hore.exists_mul_eq hr₁0 hr₂0 with ⟨u, v, hu, hv, huv⟩
  refine ⟨f (u * s₁), f (v * s₂),
    fun h0 ↦ mul_ne_zero hu hs₁ (hfinj (by simpa using h0)),
    fun h0 ↦ mul_ne_zero hv hs₂ (hfinj (by simpa using h0)), ?_⟩
  calc
    f (u * s₁) * x = f u * (f s₁ * x) := by rw [map_mul, mul_assoc]
    _ = f (u * r₁) := by rw [← hr₁, ← map_mul]
    _ = f (v * r₂) := by rw [huv]
    _ = f (v * s₂) * y := by rw [map_mul, hr₂, ← mul_assoc, ← map_mul]

/-- If $R$ is a left Ore domain and $f : R \to+* Q$ is an injective ring homomorphism into a domain
$Q$ that clears left denominators into $\mathrm{range}(f)$, then $\mathrm{ludim}(Q) = 1$. -/
theorem Ring.leftUniformDim_eq_one_of_exists_mul_mem_range {R Q : Type*} [Ring R] [Ring Q]
    [IsDomain Q] (hore : IsLeftOreDomain R) (f : R →+* Q) (hfinj : Function.Injective f)
    (hclear : ∀ q : Q, ∃ s : R, s ≠ 0 ∧ f s * q ∈ Set.range f) :
    Ring.leftUniformDim Q = 1 :=
  (hore.of_exists_mul_mem_range f hfinj hclear).leftUniformDim_eq_one

/-- In an Ore localization $R[S^{-1}]$ of a ring $R$ at a submonoid $S \le
\mathrm{nonZeroDivisorsLeft}(R)$, a fraction $r /_{\mathrm{o}} s$ vanishes if and only if
$r = 0$. -/
theorem OreLocalization.oreDiv_eq_zero_iff_of_le_nonZeroDivisorsLeft {R : Type*} [Ring R]
    {S : Submonoid R} [OreLocalization.OreSet S] (hS : S ≤ nonZeroDivisorsLeft R)
    {r : R} {s : S} :
    (r /ₒ s : R[S⁻¹]) = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, fun hr ↦ by rw [hr, OreLocalization.zero_oreDiv']⟩
  have hmul : (OreLocalization.numeratorRingHom (s : R) : R[S⁻¹]) * (r /ₒ s) =
      OreLocalization.numeratorRingHom r :=
    OreLocalization.mul_cancel
  rw [h, mul_zero] at hmul
  exact OreLocalization.numeratorHom_inj hS
    ((hmul.symm.trans (map_zero (OreLocalization.numeratorRingHom (R := R) (S := S))).symm))

/-- In an Ore localization $R[S^{-1}]$ of a ring $R$ at a regular submonoid $S \le R^0$, a fraction
$r /_{\mathrm{o}} s$ vanishes if and only if $r = 0$. -/
theorem OreLocalization.oreDiv_eq_zero_iff {R : Type*} [Ring R] {S : Submonoid R}
    [OreLocalization.OreSet S] (hS : OreLocalization.IsRegularSubmonoid S) {r : R} {s : S} :
    (r /ₒ s : R[S⁻¹]) = 0 ↔ r = 0 :=
  OreLocalization.oreDiv_eq_zero_iff_of_le_nonZeroDivisorsLeft hS.le_nonZeroDivisorsLeft

/-- Any left Ore localization $h : R \to+* T$ of a left Ore domain $R$ is a left Ore domain. -/
theorem OreLocalization.IsLeftOreLocalization.isLeftOreDomain {R T : Type*} [Ring R] [Ring T]
    {S : Submonoid R} {h : R →+* T} (hore : IsLeftOreDomain R)
    (hh : OreLocalization.IsLeftOreLocalization S h) :
    IsLeftOreDomain T := by
  have : IsDomain R := hore.toIsDomain
  have : IsDomain T := hh.isDomain
  refine hore.of_exists_mul_mem_range h hh.injective fun q ↦ ?_
  rcases hh.exists_mul_eq q with ⟨a, s, hsq⟩
  refine ⟨s, fun h0 ↦ ?_, a, hsq.symm⟩
  have hunit : IsUnit (h s) := hh.isUnit s
  rw [h0, map_zero] at hunit
  exact not_isUnit_zero hunit

/-- If $R$ is a left Ore domain and $S \le R^0$ is a regular left Ore submonoid, then the Ore
localization $R[S^{-1}]$ is a left Ore domain (`IsLeftOreDomain`). -/
theorem OreLocalization.isLeftOreDomain {R : Type*} [Ring R] {S : Submonoid R}
    [OreLocalization.OreSet S] (hS : OreLocalization.IsRegularSubmonoid S)
    (hore : IsLeftOreDomain R) : IsLeftOreDomain R[S⁻¹] :=
  (OreLocalization.isLeftOreLocalization_numeratorRingHom hS.le_nonZeroDivisorsLeft).isLeftOreDomain
    hore

/-- If $R$ is a left Ore domain and $S \le R^0$ is a regular left Ore submonoid, then
$\mathrm{ludim}(R[S^{-1}]) = 1$. -/
theorem OreLocalization.leftUniformDim_eq_one {R : Type*} [Ring R] {S : Submonoid R}
    [OreLocalization.OreSet S] (hS : OreLocalization.IsRegularSubmonoid S)
    (hore : IsLeftOreDomain R) : Ring.leftUniformDim R[S⁻¹] = 1 :=
  (OreLocalization.isLeftOreDomain hS hore).leftUniformDim_eq_one

namespace Int

/-- The ring of integers $\mathbb{Z}$ is a left Ore domain (`IsLeftOreDomain`). -/
instance instIsLeftOreDomain : IsLeftOreDomain ℤ :=
  IsLeftOreDomain.of_commSemiring

end Int

/-- Over any nontrivial semiring $R$, the noncommutative free monoid algebra
$R\langle x, y \rangle = \mathrm{MonoidAlgebra}\, R\, (\mathrm{FreeMonoid}\, \mathrm{Bool})$ on two
generators is not a left Ore domain (`IsLeftOreDomain`). -/
theorem not_isLeftOreDomain_monoidAlgebra_freeMonoid_bool {R : Type*} [Semiring R] [Nontrivial R] :
    ¬ IsLeftOreDomain (MonoidAlgebra R (FreeMonoid Bool)) := by
  intro hore
  rcases hore.exists_mul_eq
      (a := MonoidAlgebra.single (FreeMonoid.of false) 1)
      (b := MonoidAlgebra.single (FreeMonoid.of true) 1)
      (by simp) (by simp) with ⟨r, s, hr, _, hrs⟩
  refine hr ?_
  ext w
  have h := congr_arg (fun f : MonoidAlgebra R (FreeMonoid Bool) ↦
    f.coeff (w * FreeMonoid.of false)) hrs
  have hsame : (r * MonoidAlgebra.single (FreeMonoid.of false) 1).coeff
      (w * FreeMonoid.of false) = r.coeff w := by
    rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul w, mul_one]
    exact fun _ _ ↦ mul_left_inj (FreeMonoid.of false)
  have hne : (s * MonoidAlgebra.single (FreeMonoid.of true) 1).coeff
      (w * FreeMonoid.of false) = 0 := by
    classical
    rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun m₁ _ ↦ ?_
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    refine ite_eq_right_iff.mpr fun heq ↦ ?_
    have hlen := congr_arg (fun u ↦ (FreeMonoid.toList u).getLast?) heq
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_of,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, List.getLast?_singleton, Option.some.injEq] at hlen
    exact absurd hlen (by decide)
  rw [hsame, hne] at h
  exact h

/-- Over any domain $R$, the noncommutative free monoid algebra $R\langle x, y \rangle =
\mathrm{MonoidAlgebra}\, R\, (\mathrm{FreeMonoid}\, \mathrm{Bool})$ is a domain of infinite left
uniform dimension ($\mathrm{ludim}(R\langle x, y \rangle) = \top$). -/
theorem leftUniformDim_monoidAlgebra_freeMonoid_bool_eq_top {R : Type*} [Ring R] [IsDomain R] :
    Ring.leftUniformDim (MonoidAlgebra R (FreeMonoid Bool)) = ⊤ :=
  Ring.leftUniformDim_eq_top_of_not_isLeftOreDomain
    not_isLeftOreDomain_monoidAlgebra_freeMonoid_bool

/-- Over any nontrivial commutative semiring $R$, the two-generator free associative algebra
$\mathrm{FreeAlgebra}\, R\, \mathrm{Bool}$ is not a left Ore domain (`IsLeftOreDomain`). -/
theorem not_isLeftOreDomain_freeAlgebra_bool {R : Type*} [CommSemiring R] [Nontrivial R] :
    ¬ IsLeftOreDomain (FreeAlgebra R Bool) := by
  rw [(FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R)
    (X := Bool)).toRingEquiv.isLeftOreDomain_iff]
  exact not_isLeftOreDomain_monoidAlgebra_freeMonoid_bool

/-- Over any commutative domain $R$ (such as $\mathbb{Z}$ or $\mathbb{Q}$), the two-generator free
associative algebra $\mathrm{FreeAlgebra}\, R\, \mathrm{Bool}$ has infinite left uniform dimension
($\mathrm{ludim}(\mathrm{FreeAlgebra}\, R\, \mathrm{Bool}) = \top$). -/
theorem leftUniformDim_freeAlgebra_bool_eq_top {R : Type*} [CommRing R] [IsDomain R] :
    Ring.leftUniformDim (FreeAlgebra R Bool) = ⊤ := by
  rw [(FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R)
    (X := Bool)).toRingEquiv.leftUniformDim_eq]
  exact leftUniformDim_monoidAlgebra_freeMonoid_bool_eq_top

/-- Positive non-vacuity witness for `IsLeftOreDomain` on $\mathbb{Z}$. -/
theorem exists_isLeftOreDomain :
    ∃ (R : Type) (_ : Ring R) (_ : IsDomain R), IsLeftOreDomain R :=
  ⟨ℤ, inferInstance, inferInstance, Int.instIsLeftOreDomain⟩

/-- Negative non-tautology witness for `IsLeftOreDomain` on the domain
$\mathbb{Z}\langle x, y \rangle$. -/
theorem exists_not_isLeftOreDomain :
    ∃ (R : Type) (_ : Ring R) (_ : IsDomain R), ¬ IsLeftOreDomain R :=
  ⟨MonoidAlgebra ℤ (FreeMonoid Bool), inferInstance, inferInstance,
    not_isLeftOreDomain_monoidAlgebra_freeMonoid_bool⟩

end ExtensionsAndWitnesses

section OreSetNonZeroDivisors

/-- Right-cancellation descent in a domain $R$: if $s a b^N = \sum_{i < N} c_i a b^i$ with
$b, s \in R^0$, then there exist $r' \in R$ and $s' \in R^0$ such that $s' a = r' b$. -/
theorem OreLocalization.exists_ore_of_sum_range {R : Type*} [Ring R] [IsDomain R]
    (a : R) (b s : R⁰) :
    ∀ (N : ℕ) (c : ℕ → R),
      (s : R) * a * (b : R) ^ N = ∑ i ∈ Finset.range N, c i * (a * (b : R) ^ i) →
      ∃ (r' : R) (s' : R⁰), (s' : R) * a = r' * (b : R)
  | 0, _, h => by
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty] at h
    exact ⟨0, s, by rw [h, zero_mul]⟩
  | k + 1, c, h => by
    rw [Finset.sum_range_succ', pow_zero, mul_one] at h
    by_cases hc0 : c 0 = 0
    · rw [hc0, zero_mul, add_zero] at h
      have h' : ((s : R) * a * (b : R) ^ k) * (b : R) =
          (∑ j ∈ Finset.range k, c (j + 1) * (a * (b : R) ^ j)) * (b : R) := by
        simpa only [pow_succ, ← mul_assoc, Finset.sum_mul] using h
      exact OreLocalization.exists_ore_of_sum_range a b s k (fun j ↦ c (j + 1))
        (mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero b) h')
    · refine ⟨(s : R) * a * (b : R) ^ k - ∑ j ∈ Finset.range k, c (j + 1) * (a * (b : R) ^ j),
        ⟨c 0, mem_nonZeroDivisors_of_ne_zero hc0⟩, ?_⟩
      rw [sub_mul, Finset.sum_mul]
      have h' : (s : R) * a * (b : R) ^ k * (b : R) =
          (∑ j ∈ Finset.range k, c (j + 1) * (a * (b : R) ^ j) * (b : R)) + c 0 * a := by
        simpa only [pow_succ, ← mul_assoc] using h
      exact eq_sub_of_add_eq' h'.symm

/-- In any left Ore domain $R$, the regular submonoid $R^0$ satisfies
`OreLocalization.SatisfiesLeftOre`. -/
theorem IsLeftOreDomain.satisfiesLeftOre_nonZeroDivisors {R : Type*} [Ring R]
    (h : IsLeftOreDomain R) : OreLocalization.SatisfiesLeftOre R⁰ := by
  have : IsDomain R := h.toIsDomain
  rw [OreLocalization.satisfiesLeftOre_iff]
  intro a s
  by_cases ha : a = 0
  · exact ⟨0, 1, by simp [ha]⟩
  · rcases h.exists_mul_eq ha (nonZeroDivisors.coe_ne_zero s) with ⟨s', a', hs', _, heq⟩
    exact ⟨a', ⟨s', mem_nonZeroDivisors_of_ne_zero hs'⟩, heq⟩

/-- A domain $R$ is a left Ore domain if and only if $R^0$ satisfies
`OreLocalization.SatisfiesLeftOre`. -/
theorem isLeftOreDomain_iff_satisfiesLeftOre_nonZeroDivisors {R : Type*} [Ring R] [IsDomain R] :
    IsLeftOreDomain R ↔ OreLocalization.SatisfiesLeftOre R⁰ := by
  refine ⟨IsLeftOreDomain.satisfiesLeftOre_nonZeroDivisors, fun hore ↦ ?_⟩
  rw [OreLocalization.satisfiesLeftOre_iff] at hore
  refine isLeftOreDomain_iff_exists_mul_eq.mpr fun a b ha hb ↦ ?_
  obtain ⟨a', s', heq⟩ := hore a ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩
  have hs'0 : (s' : R) ≠ 0 := nonZeroDivisors.coe_ne_zero s'
  exact ⟨s', a', hs'0, left_ne_zero_of_mul (heq ▸ mul_ne_zero hs'0 ha), heq⟩

/-- Canonical `OreLocalization.OreSet` structure on the regular submonoid $R^0$ of a left Ore
domain $R$. -/
@[instance_reducible]
noncomputable def IsLeftOreDomain.oreSetNonZeroDivisors {R : Type*} [Ring R]
    (h : IsLeftOreDomain R) : OreLocalization.OreSet R⁰ :=
  OreLocalization.oreSetOfRegularAndLeftOre
    (OreLocalization.isRegularSubmonoid_iff.mpr le_rfl)
    h.satisfiesLeftOre_nonZeroDivisors

/-- A domain $R$ is a left Ore domain if and only if $R^0$ admits a left
`OreLocalization.OreSet` structure. -/
theorem isLeftOreDomain_iff_nonempty_oreSet_nonZeroDivisors {R : Type*} [Ring R] [IsDomain R] :
    IsLeftOreDomain R ↔ Nonempty (OreLocalization.OreSet R⁰) :=
  ⟨fun h ↦ ⟨h.oreSetNonZeroDivisors⟩, fun ⟨_⟩ ↦
    isLeftOreDomain_iff_satisfiesLeftOre_nonZeroDivisors.mpr
      (OreLocalization.satisfiesLeftOre_iff.mpr fun r s ↦
        ⟨OreLocalization.oreNum r s, OreLocalization.oreDenom r s, OreLocalization.ore_eq r s⟩)⟩

/-- Canonical `OreLocalization.OreSet` structure on $R^0$ for any left Noetherian domain $R$. -/
@[instance_reducible]
noncomputable def oreSetOfIsNoetherianDomain {R : Type*} [Ring R] [IsDomain R]
    [IsNoetherianRing R] : OreLocalization.OreSet R⁰ :=
  IsNoetherianRing.isLeftOreDomain.oreSetNonZeroDivisors

/-- The opposite semiring $R^{\mathrm{op}}$ is left Noetherian if and only if $R$ is Noetherian as
a right $R$-module (`IsNoetherian Rᵐᵒᵖ R`). -/
theorem isNoetherianRing_mulOpposite_iff {R : Type*} [Semiring R] :
    IsNoetherianRing Rᵐᵒᵖ ↔ IsNoetherian Rᵐᵒᵖ R :=
  (MulOpposite.opLinearEquiv Rᵐᵒᵖ).isNoetherian_iff.symm

/-- If $R$ is right Noetherian (`IsNoetherian Rᵐᵒᵖ R`), then $R^{\mathrm{op}}$ is a left
Noetherian semiring. -/
theorem isNoetherianRing_mulOpposite {R : Type*} [Semiring R] [IsNoetherian Rᵐᵒᵖ R] :
    IsNoetherianRing Rᵐᵒᵖ :=
  isNoetherianRing_mulOpposite_iff.mpr inferInstance

/-- Canonical `OreLocalization.OreSet` structure on $(R^{\mathrm{op}})^0$ for any right Noetherian
domain $R$. -/
@[instance_reducible]
noncomputable def oreSetOpOfIsRightNoetherianDomain {R : Type*} [Ring R] [IsDomain R]
    [IsNoetherian Rᵐᵒᵖ R] : OreLocalization.OreSet (Rᵐᵒᵖ)⁰ :=
  have : IsNoetherianRing Rᵐᵒᵖ := isNoetherianRing_mulOpposite
  oreSetOfIsNoetherianDomain

/-- Every right Noetherian domain $R$ satisfies the right Ore condition
`OreLocalization.SatisfiesRightOre` on $R^0$. -/
theorem satisfiesRightOre_nonZeroDivisors_of_isRightNoetherianDomain {R : Type*} [Ring R]
    [IsDomain R] [IsNoetherian Rᵐᵒᵖ R] : OreLocalization.SatisfiesRightOre R⁰ := by
  have : IsNoetherianRing Rᵐᵒᵖ := isNoetherianRing_mulOpposite
  exact OreLocalization.satisfiesRightOre_nonZeroDivisors_iff_satisfiesLeftOre_op.mpr
    (IsNoetherianRing.isLeftOreDomain (R := Rᵐᵒᵖ)).satisfiesLeftOre_nonZeroDivisors

/-- In any right Noetherian domain $R$, for all $r \in R$ and $s \in R^0$ there exist $r' \in R$
and $s' \in R^0$ such that $r s' = s r'$. -/
theorem exists_right_ore_of_isRightNoetherianDomain {R : Type*} [Ring R] [IsDomain R]
    [IsNoetherian Rᵐᵒᵖ R] (r : R) (s : R⁰) :
    ∃ (r' : R) (s' : R⁰), r * (s' : R) = (s : R) * r' :=
  (OreLocalization.satisfiesRightOre_iff.mp
    satisfiesRightOre_nonZeroDivisors_of_isRightNoetherianDomain) r s

end OreSetNonZeroDivisors

section GoldieQuotientRing

/-- The classical left quotient ring (Goldie quotient ring) $Q(R) = R[(R^0)^{-1}]$ of a ring $R$
equipped with a left `OreLocalization.OreSet` structure on its regular submonoid $R^0$. When $R$ is
a left Ore domain, `GoldieQuotient R` is the Goldie division ring of fractions; when $R$ is a
semiprime left Goldie ring, `GoldieQuotient R` is its semisimple classical left quotient ring. -/
abbrev GoldieQuotient (R : Type*) [Ring R] [OreLocalization.OreSet R⁰] : Type _ :=
  OreLocalization R⁰ R

namespace GoldieQuotient

section GeneralRing

variable {R : Type*} [Ring R] [OreLocalization.OreSet R⁰]

/-- Over any ring $R$ equipped with `[OreLocalization.OreSet R⁰]`, the canonical homomorphism
`OreLocalization.numeratorRingHom` into `GoldieQuotient R` is a left Ore localization at $R^0$. -/
theorem isLeftOreLocalization_numeratorRingHom :
    OreLocalization.IsLeftOreLocalization R⁰
      (OreLocalization.numeratorRingHom : R →+* GoldieQuotient R) :=
  OreLocalization.isLeftOreLocalization_numeratorRingHom
    (OreLocalization.IsRegularSubmonoid.le_nonZeroDivisorsLeft
      (OreLocalization.isRegularSubmonoid_iff.mpr le_rfl))

/-- If $R^0$ also satisfies `OreLocalization.SatisfiesRightOre`, then
`OreLocalization.numeratorRingHom` into `GoldieQuotient R` is simultaneously a right Ore
localization at $R^0$. -/
theorem isRightOreLocalization_numeratorRingHom (hore : OreLocalization.SatisfiesRightOre R⁰) :
    OreLocalization.IsRightOreLocalization R⁰
      (OreLocalization.numeratorRingHom : R →+* GoldieQuotient R) :=
  isLeftOreLocalization_numeratorRingHom.isRightOreLocalization hore

/-- The canonical numerator ring homomorphism $R \to+* \mathrm{GoldieQuotient}(R)$,
$r \mapsto r /_{\mathrm{o}} 1$, is injective. -/
theorem numeratorRingHom_injective :
    Function.Injective (OreLocalization.numeratorRingHom : R →+* GoldieQuotient R) :=
  isLeftOreLocalization_numeratorRingHom.injective

/-- Multiplying an Ore fraction $a /_{\mathrm{o}} b \in \mathrm{GoldieQuotient}(R)$ on the left by
the canonical image of its denominator $b \in R^0$ recovers the canonical image of $a$. -/
theorem numeratorRingHom_mul_oreDiv (a : R) (b : R⁰) :
    (OreLocalization.numeratorRingHom (b : R) : GoldieQuotient R) * (a /ₒ b) =
      OreLocalization.numeratorRingHom a :=
  OreLocalization.mul_cancel

/-- A fraction $r /_{\mathrm{o}} s$ in `GoldieQuotient R` vanishes if and only if $r = 0$. -/
@[simp, grind =]
theorem oreDiv_eq_zero_iff {r : R} {s : R⁰} :
    (r /ₒ s : GoldieQuotient R) = 0 ↔ r = 0 :=
  OreLocalization.oreDiv_eq_zero_iff (OreLocalization.isRegularSubmonoid_iff.mpr le_rfl)

/-- A fraction $r /_{\mathrm{o}} 1$ with denominator $1$ in `GoldieQuotient R` vanishes if and only
if $r = 0$. -/
theorem oreDiv_one_eq_zero_iff {r : R} :
    (r /ₒ (1 : R⁰) : GoldieQuotient R) = 0 ↔ r = 0 :=
  oreDiv_eq_zero_iff

/-- The canonical image `OreLocalization.numeratorRingHom r` in `GoldieQuotient R` vanishes if and
only if $r = 0$. -/
theorem numeratorRingHom_eq_zero_iff {r : R} :
    (OreLocalization.numeratorRingHom r : GoldieQuotient R) = 0 ↔ r = 0 :=
  oreDiv_one_eq_zero_iff

/-- In a nontrivial ring $R$, every regular element $b \in R^0$ gives a nonzero fraction
$b /_{\mathrm{o}} 1$ in `GoldieQuotient R`. -/
theorem coe_oreDiv_one_ne_zero [Nontrivial R] (b : R⁰) :
    ((b : R) /ₒ (1 : R⁰) : GoldieQuotient R) ≠ 0 :=
  oreDiv_one_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero b)

/-- In a nontrivial ring $R$, the canonical image `OreLocalization.numeratorRingHom b` of any
regular element $b \in R^0$ in `GoldieQuotient R` is nonzero. -/
theorem numeratorRingHom_coe_ne_zero [Nontrivial R] (b : R⁰) :
    (OreLocalization.numeratorRingHom (b : R) : GoldieQuotient R) ≠ 0 :=
  coe_oreDiv_one_ne_zero b

/-- Every central element $c \in Z(R)$ maps under `OreLocalization.numeratorRingHom` into the
center $Z(\mathrm{GoldieQuotient}(R))$. -/
theorem numeratorRingHom_mem_center {c : R} (hc : c ∈ Subring.center R) :
    (OreLocalization.numeratorRingHom c : GoldieQuotient R) ∈
      Subring.center (GoldieQuotient R) := by
  rw [Subring.mem_center_iff]
  refine OreLocalization.ind fun r s ↦ ?_
  rw [OreLocalization.numeratorRingHom_apply, OreLocalization.mul_div_one,
    OreLocalization.oreDiv_mul_char c r 1 s c s (Subring.mem_center_iff.mp hc (s : R)),
    mul_one, Subring.mem_center_iff.mp hc r]

end GeneralRing

section Domain

variable {R : Type*} [Ring R] [IsDomain R] [OreLocalization.OreSet R⁰]

/-- The Goldie division ring `GoldieQuotient R` of a domain $R$ with `[OreLocalization.OreSet R⁰]`
is itself a left Ore domain (`IsLeftOreDomain`). -/
theorem isLeftOreDomain : IsLeftOreDomain (GoldieQuotient R) :=
  IsLeftOreDomain.of_divisionRing

/-- The Goldie division ring `GoldieQuotient R` of a domain $R$ with `[OreLocalization.OreSet R⁰]`
is uniform as a left module over itself (`Module.IsUniform`). -/
theorem isUniform : Module.IsUniform (GoldieQuotient R) (GoldieQuotient R) :=
  isLeftOreDomain.isUniform

/-- The Goldie division ring `GoldieQuotient R` of a domain $R$ with `[OreLocalization.OreSet R⁰]`
has left uniform dimension $1$ ($\mathrm{ludim}(Q(R)) = 1$). -/
theorem leftUniformDim_eq_one : Ring.leftUniformDim (GoldieQuotient R) = 1 :=
  isLeftOreDomain.leftUniformDim_eq_one

/-- The center $Z(\mathrm{GoldieQuotient}(R))$ of the Goldie division ring of fractions is closed
under inversion. -/
theorem inv_mem_center {z : GoldieQuotient R}
    (hz : z ∈ Subring.center (GoldieQuotient R)) :
    z⁻¹ ∈ Subring.center (GoldieQuotient R) := by
  rw [Subring.mem_center_iff] at hz ⊢
  exact fun x ↦ (Commute.inv_right₀ (hz x)).eq

end Domain

end GoldieQuotient

end GoldieQuotientRing
