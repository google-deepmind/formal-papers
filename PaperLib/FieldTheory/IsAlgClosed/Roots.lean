module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Radical Polynomials, Univariate Nullstellensatz, Resultants, and Partial Fractions

This module develops the root-theoretic, resultant, and rational partial-fraction infrastructure
for univariate polynomials over algebraically closed fields and over arbitrary base fields equipped
with an algebraically closed extension, without characteristic restrictions:

1. **Monic squarefree radical polynomial (`Polynomial.radicalPoly`)**:
   for any polynomial `p : K[X]` over a field `K`, `p.radicalPoly` is the monic product
   `∏ a : p.rootSet K, (X - C (a : K))` over the distinct roots of `p` in `K`. Over any field it is
   monic (`Polynomial.monic_radicalPoly`), separable (`Polynomial.separable_radicalPoly`), and
   squarefree (`Polynomial.squarefree_radicalPoly`), with natural degree `#(p.rootSet K)`
   (`Polynomial.natDegree_radicalPoly`), the same root set (`Polynomial.rootSet_radicalPoly`), and
   `p.radicalPoly ∣ p` for `p ≠ 0` (`Polynomial.radicalPoly_dvd`). When `K` is algebraically
   closed, `p ∣ p.radicalPoly ^ p.natDegree` for `p ≠ 0`
   (`Polynomial.dvd_radicalPoly_pow_natDegree`), and monic divisors of `p.radicalPoly` are
   characterized by squarefreeness and root-set inclusion (`Polynomial.monic_dvd_radicalPoly_iff`).
2. **Characteristic-free univariate Nullstellensatz (`Polynomial.exists_dvd_pow_tfae`)**:
   for any field extension `Ω / k` with `Ω` algebraically closed and any `p, q : k[X]` with
   `p ≠ 0`, `∃ m : ℕ, p ∣ q ^ m`, the explicit bound `p ∣ q ^ p.natDegree`, and the geometric
   inclusion `∀ α : Ω, aeval α p = 0 → aeval α q = 0` are equivalent.
3. **Resultant root-product formulas and common-root criteria**:
   for any `f, g : k[X]` and algebraically closed `Ω / k`, `algebraMap k Ω (f.resultant g)` equals
   both the root-evaluation product (`Polynomial.algebraMap_resultant_eq_prod_aroots_aeval`) and
   the symmetric root-difference product (`Polynomial.algebraMap_resultant_eq_prod_aroots_sub`).
   For `f ≠ 0` and `g ≠ 0`, `f.resultant g = 0` if and only if `f` and `g` share a root in `Ω`
   (`Polynomial.resultant_eq_zero_iff_exists_common_aroot`), equivalently `f.resultant g ≠ 0` if
   and only if `f.rootSet Ω` and `g.rootSet Ω` are disjoint
   (`Polynomial.resultant_ne_zero_iff_disjoint_rootSet`).
4. **Logarithmic derivative identity and complete partial fraction decomposition**:
   over an algebraically closed field `K`, `p.derivative.eval z / p.eval z` expands over
   `p.rootSet K` weighted by `p.rootMultiplicity`
   (`Polynomial.eval_derivative_div_eval_eq_sum_rootSet`), every pair `p, q : K[X]` with `q ≠ 0`
   and `p.degree < q.degree` admits a unique primary numerator family `r : q.rootSet K → K[X]`
   (`Polynomial.existsUnique_partial_fractions`) whose evaluations expand `p.eval z / q.eval z`
   (`Polynomial.eval_div_eval_eq_sum_rootSet_pow`,
   `Polynomial.forall_eval_div_eq_sum_rootSet_pow_iff`), and when `q` is separable the numerators
   specialize uniquely to the Lagrange residues `p.eval a / q.derivative.eval a`
   (`Polynomial.eq_sum_rootSet_lagrange`, `Polynomial.eval_div_eval_eq_sum_rootSet`,
   `Polynomial.eq_eval_div_derivative_of_forall_eval_div_eq`).
5. **Characteristic-sensitive witnesses**:
   contrasting `X ^ 2 - 1` over `ℂ` (`Separable`, `radicalPoly = X ^ 2 - 1` of degree `2`) against
   `X ^ 2 - 1` over `AlgebraicClosure (ZMod 2)` (`¬ Separable`, `radicalPoly = X + 1` of degree `1`,
   dividing `(X + 1) ^ 2` but not `X + 1`;
   `Polynomial.radicalPoly_X_sq_sub_one_char_zero_and_two_witness`).

## Main declarations
- `Polynomial.radicalPoly`
- `Polynomial.monic_radicalPoly`
- `Polynomial.separable_radicalPoly`
- `Polynomial.squarefree_radicalPoly`
- `Polynomial.natDegree_radicalPoly`
- `Polynomial.isRoot_radicalPoly_iff`
- `Polynomial.rootSet_radicalPoly`
- `Polynomial.radicalPoly_dvd`
- `Polynomial.dvd_radicalPoly_pow_natDegree`
- `Polynomial.monic_dvd_radicalPoly_iff`
- `Polynomial.eq_radicalPoly_iff`
- `Polynomial.Monic.radicalPoly_eq_self_iff`
- `Polynomial.exists_dvd_pow_tfae`
- `Polynomial.exists_dvd_pow_iff_forall_aeval_eq_zero`
- `Polynomial.dvd_pow_natDegree_iff_forall_aeval_eq_zero`
- `Polynomial.algebraMap_resultant_eq_prod_aroots_aeval`
- `Polynomial.algebraMap_resultant_eq_prod_aroots_sub`
- `Polynomial.resultant_eq_zero_iff_exists_common_aroot`
- `Polynomial.resultant_ne_zero_iff_disjoint_rootSet`
- `Polynomial.eval_div_eval_eq_sum_rootSet_pow`
- `Polynomial.eval_derivative_div_eval_eq_sum_rootSet`
- `Polynomial.existsUnique_partial_fractions`
- `Polynomial.forall_eval_div_eq_sum_rootSet_pow_iff`
- `Polynomial.eq_sum_rootSet_lagrange`
- `Polynomial.eval_div_eval_eq_sum_rootSet`
- `Polynomial.eq_eval_div_derivative_of_forall_eval_div_eq`
- `Polynomial.radicalPoly_X_sq_sub_one_complex`
- `Polynomial.natDegree_radicalPoly_X_sq_sub_one_complex`
- `Polynomial.radicalPoly_X_sq_sub_one_algClosure_zmod_two`
- `Polynomial.natDegree_radicalPoly_X_sq_sub_one_algClosure_zmod_two`
- `Polynomial.radicalPoly_X_sq_sub_one_char_zero_and_two_witness`
-/

public section

namespace Polynomial

/-! ### Monic squarefree radical polynomial -/

section RadicalPolyField

variable {K : Type*} [Field K]

/-- The monic squarefree radical polynomial of `p : K[X]` over a field `K`, defined as the product
`∏ a : p.rootSet K, (X - C (a : K))` over the distinct roots of `p` in `K`. Over an algebraically
closed field `K`, `p.radicalPoly` captures the full set of roots of `p`; for `p = 0` or constant
`p`, `p.rootSet K` is empty and `p.radicalPoly = 1`. -/
noncomputable def radicalPoly (p : K[X]) : K[X] :=
  ∏ a : p.rootSet K, (X - C (a : K))

/-- Definitional unfolding of `Polynomial.radicalPoly` as a product over `p.rootSet K`. -/
theorem radicalPoly_def (p : K[X]) : p.radicalPoly = ∏ a : p.rootSet K, (X - C (a : K)) := by rfl

/-- The radical polynomial of `0 : K[X]` is `1`. -/
@[simp, grind =]
theorem radicalPoly_zero : (0 : K[X]).radicalPoly = 1 := by simp [radicalPoly_def]

/-- The radical polynomial of any constant polynomial `C c` is `1`. -/
@[simp, grind =]
theorem radicalPoly_C (c : K) : (C c).radicalPoly = 1 := by simp [radicalPoly_def]

/-- The radical polynomial of `1 : K[X]` is `1`. -/
@[simp, grind =]
theorem radicalPoly_one : (1 : K[X]).radicalPoly = 1 := by simpa using radicalPoly_C (1 : K)

/-- Negating a polynomial preserves its monic radical polynomial. -/
@[simp, grind =]
theorem radicalPoly_neg (p : K[X]) : (-p).radicalPoly = p.radicalPoly := by
  rw [radicalPoly_def, radicalPoly_def]
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun x ↦ by rw [rootSet_neg]) _ _ fun _ ↦ rfl

/-- For every `p : K[X]`, `p.radicalPoly` is monic. -/
theorem monic_radicalPoly (p : K[X]) : p.radicalPoly.Monic :=
  monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C (a : K)

/-- For every `p : K[X]`, `p.radicalPoly` is nonzero. -/
theorem radicalPoly_ne_zero (p : K[X]) : p.radicalPoly ≠ 0 :=
  (monic_radicalPoly p).ne_zero

/-- Evaluating `p.radicalPoly` at `x : K` computes `∏ a : p.rootSet K, (x - a)`. -/
theorem eval_radicalPoly (p : K[X]) (x : K) :
    p.radicalPoly.eval x = ∏ a : p.rootSet K, (x - (a : K)) := by
  simp [radicalPoly_def, eval_prod]

/-- `p.radicalPoly` vanishes at `x : K` if and only if `x ∈ p.rootSet K`. -/
@[simp, grind =]
theorem eval_radicalPoly_eq_zero_iff {p : K[X]} {x : K} :
    p.radicalPoly.eval x = 0 ↔ x ∈ p.rootSet K := by
  rw [eval_radicalPoly, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- `x : K` is a root of `p.radicalPoly` if and only if `x ∈ p.rootSet K`. -/
@[grind =]
theorem isRoot_radicalPoly_iff {p : K[X]} {x : K} :
    p.radicalPoly.IsRoot x ↔ x ∈ p.rootSet K :=
  eval_radicalPoly_eq_zero_iff

/-- `p.radicalPoly` has the same set of roots in `K` as `p`. -/
@[simp]
theorem rootSet_radicalPoly (p : K[X]) : p.radicalPoly.rootSet K = p.rootSet K := by
  ext x
  simp [(monic_radicalPoly p).mem_rootSet]

/-- Forming the monic radical polynomial is idempotent on `K[X]`. -/
@[simp, grind =]
theorem radicalPoly_radicalPoly (p : K[X]) : p.radicalPoly.radicalPoly = p.radicalPoly := by
  rw [radicalPoly_def p.radicalPoly]
  conv_rhs => rw [radicalPoly_def p]
  exact Fintype.prod_equiv
    (Equiv.subtypeEquivRight fun x ↦ by rw [rootSet_radicalPoly]) _ _ fun _ ↦ rfl

/-- The natural degree of `p.radicalPoly` equals the number of distinct roots of `p` in `K`. -/
@[simp]
theorem natDegree_radicalPoly (p : K[X]) :
    p.radicalPoly.natDegree = Fintype.card (p.rootSet K) := by
  rw [radicalPoly_def,
    natDegree_prod_of_monic Finset.univ (fun a : p.rootSet K ↦ X - C (a : K))
      fun a _ ↦ monic_X_sub_C (a : K)]
  simp

/-- The formal degree of `p.radicalPoly` equals `Fintype.card (p.rootSet K)`. -/
@[simp]
theorem degree_radicalPoly (p : K[X]) : p.radicalPoly.degree = Fintype.card (p.rootSet K) := by
  rw [degree_eq_natDegree (radicalPoly_ne_zero p), natDegree_radicalPoly]

/-- Over any field (in arbitrary characteristic), `p.radicalPoly` is separable because its linear
factors over distinct roots are pairwise coprime. -/
theorem separable_radicalPoly (p : K[X]) : p.radicalPoly.Separable := by
  rw [radicalPoly_def]
  exact separable_prod'
    (fun a _ b _ hab ↦ pairwise_coprime_X_sub_C Subtype.coe_injective hab)
    (fun _ _ ↦ separable_X_sub_C)

/-- Over any field, `p.radicalPoly` is squarefree. -/
theorem squarefree_radicalPoly (p : K[X]) : Squarefree p.radicalPoly :=
  (separable_radicalPoly p).squarefree

/-- The radical polynomial `p.radicalPoly` divides every nonzero polynomial `p : K[X]`. -/
theorem radicalPoly_dvd {p : K[X]} (hp : p ≠ 0) : p.radicalPoly ∣ p := by
  rw [radicalPoly_def]
  refine Finset.prod_dvd_of_coprime
    (fun a _ b _ hab ↦ pairwise_coprime_X_sub_C Subtype.coe_injective hab) fun a _ ↦ ?_
  rw [dvd_iff_isRoot, IsRoot.def]
  simpa using (mem_rootSet_of_ne hp).mp a.property

end RadicalPolyField

section RadicalPolyAlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field `K`, every nonzero polynomial `p : K[X]` divides
`p.radicalPoly ^ p.natDegree`. -/
theorem dvd_radicalPoly_pow_natDegree {p : K[X]} (hp : p ≠ 0) :
    p ∣ p.radicalPoly ^ p.natDegree := by
  classical
  have hpow : p.radicalPoly ^ p.natDegree ≠ 0 := ((monic_radicalPoly p).pow p.natDegree).ne_zero
  rw [IsAlgClosed.dvd_iff_roots_le_roots hp hpow, Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ p.roots
  · have hmem : x ∈ p.rootSet K := (mem_rootSet_of_ne hp).mpr ((mem_roots hp).mp hx)
    have hpos : 1 ≤ (p.radicalPoly.roots).count x := by
      rw [count_roots]
      exact (rootMultiplicity_pos (radicalPoly_ne_zero p)).mpr (isRoot_radicalPoly_iff.mpr hmem)
    have hle : p.roots.count x ≤ p.natDegree :=
      (Multiset.count_le_card x p.roots).trans_eq IsAlgClosed.card_roots_eq_natDegree
    rw [roots_pow, Multiset.count_nsmul]
    exact hle.trans (Nat.le_mul_of_pos_right p.natDegree hpos)
  · simp [Multiset.count_eq_zero_of_notMem hx]

/-- Over an algebraically closed field `K`, a monic polynomial `q : K[X]` divides `p.radicalPoly`
if and only if `q` is squarefree and every root of `q` in `K` is a root of `p`. -/
theorem monic_dvd_radicalPoly_iff {p q : K[X]} (hq : q.Monic) :
    q ∣ p.radicalPoly ↔ Squarefree q ∧ q.rootSet K ⊆ p.rootSet K := by
  classical
  constructor
  · intro hqd
    refine ⟨?_, fun x hx ↦ ?_⟩
    · obtain ⟨r, hr⟩ := hqd
      exact (hr ▸ squarefree_radicalPoly p).of_mul_left
    · have hqx : q.IsRoot x := by simpa [IsRoot.def] using hq.mem_rootSet.mp hx
      exact isRoot_radicalPoly_iff.mp (hqd.elim fun r hr ↦ by simp [IsRoot.def, hr, hqx.eq_zero])
  · rintro ⟨hsq, hsub⟩
    rw [IsAlgClosed.dvd_iff_roots_le_roots hq.ne_zero (radicalPoly_ne_zero p),
      Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ q.roots
    · have hqsep : q.Separable := PerfectField.separable_iff_squarefree.mpr hsq
      have hcnt : q.roots.count x ≤ 1 := Multiset.nodup_iff_count_le_one.mp (nodup_roots hqsep) x
      have hxset : x ∈ q.rootSet K := hq.mem_rootSet.mpr ((mem_roots hq.ne_zero).mp hx)
      have hpos : 1 ≤ (p.radicalPoly.roots).count x := by
        rw [count_roots]
        exact (rootMultiplicity_pos (radicalPoly_ne_zero p)).mpr
          (isRoot_radicalPoly_iff.mpr (hsub hxset))
      exact hcnt.trans hpos
    · simp [Multiset.count_eq_zero_of_notMem hx]

/-- Over an algebraically closed field `K`, `p.radicalPoly` is the unique monic squarefree
polynomial over `K` with root set `p.rootSet K`. -/
theorem eq_radicalPoly_iff {p q : K[X]} :
    q = p.radicalPoly ↔ q.Monic ∧ Squarefree q ∧ q.rootSet K = p.rootSet K := by
  refine ⟨fun h ↦ h ▸ ⟨monic_radicalPoly p, squarefree_radicalPoly p, rootSet_radicalPoly p⟩, ?_⟩
  rintro ⟨hqm, hsq, hroot⟩
  have hd1 : q ∣ p.radicalPoly := (monic_dvd_radicalPoly_iff hqm).mpr ⟨hsq, hroot.subset⟩
  have hd2 : p.radicalPoly ∣ q :=
    ((monic_dvd_radicalPoly_iff (monic_radicalPoly p)).mpr
      ⟨squarefree_radicalPoly p, (rootSet_radicalPoly p).trans_le hroot.symm.subset⟩).trans
      (radicalPoly_dvd hqm.ne_zero)
  exact eq_of_monic_of_associated hqm (monic_radicalPoly p) (associated_of_dvd_dvd hd1 hd2)

/-- For a monic polynomial `p : K[X]` over an algebraically closed field `K`,
`p.radicalPoly = p` if and only if `p` is separable. -/
theorem Monic.radicalPoly_eq_self_iff {p : K[X]} (hp : p.Monic) :
    p.radicalPoly = p ↔ p.Separable :=
  ⟨fun h ↦ h ▸ separable_radicalPoly p,
    fun hsep ↦ (eq_radicalPoly_iff.mpr ⟨hp, hsep.squarefree, rfl⟩).symm⟩

end RadicalPolyAlgClosed

/-! ### Characteristic-free univariate Nullstellensatz -/

section Nullstellensatz

variable {k : Type*} [Field k]

/-- **Characteristic-free univariate Nullstellensatz** over an arbitrary base field `k` with
respect to any algebraically closed extension `Ω / k`: for any nonzero `p : k[X]` and any
`q : k[X]`, divisibility of some power of `q` by `p`, divisibility of `q ^ p.natDegree` by `p`,
and vanishing of `q` at every root of `p` in `Ω` are equivalent. -/
theorem exists_dvd_pow_tfae (Ω : Type*) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {p q : k[X]} (hp : p ≠ 0) :
    List.TFAE [
      ∃ m : ℕ, p ∣ q ^ m,
      p ∣ q ^ p.natDegree,
      ∀ α : Ω, aeval α p = 0 → aeval α q = 0] := by
  tfae_have 2 → 1 := fun h ↦ ⟨p.natDegree, h⟩
  tfae_have 1 → 3 := by
    rintro ⟨m, r, hr⟩ α hα
    exact eq_zero_of_pow_eq_zero (n := m) (by rw [← map_pow, hr, map_mul, hα, zero_mul])
  tfae_have 3 → 2 := by
    intro hroot
    let φ : k →+* Ω := algebraMap k Ω
    rw [← map_dvd_map' φ, Polynomial.map_pow]
    have hP : p.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hp
    by_cases hQ : q.map φ = 0
    · rw [hQ]
      rcases Nat.eq_zero_or_pos p.natDegree with hdeg | hdeg
      · rw [hdeg, pow_zero]
        have hpC : p.map φ = C ((p.map φ).coeff 0) :=
          eq_C_of_natDegree_eq_zero ((natDegree_map φ).trans hdeg)
        have hc0 : (p.map φ).coeff 0 ≠ 0 := fun hc ↦ hP (by rw [hpC, hc, C_0])
        exact hpC ▸ (isUnit_C.mpr hc0.isUnit).dvd
      · rw [zero_pow hdeg.ne']
        exact dvd_zero _
    · have hsub : (p.map φ).rootSet Ω ⊆ (q.map φ).rootSet Ω := by
        intro α hα
        rw [mem_rootSet_of_ne hQ]
        have hpα : (p.map φ).eval α = 0 := by simpa using (mem_rootSet_of_ne hP).mp hα
        simpa [← eval_map_algebraMap] using hroot α (by rwa [← eval_map_algebraMap])
      have hrad_dvd : (p.map φ).radicalPoly ∣ q.map φ :=
        ((monic_dvd_radicalPoly_iff (monic_radicalPoly _)).mpr
          ⟨squarefree_radicalPoly _, (rootSet_radicalPoly _).trans_le hsub⟩).trans
          (radicalPoly_dvd hQ)
      rw [← natDegree_map φ]
      exact (dvd_radicalPoly_pow_natDegree hP).trans (pow_dvd_pow_of_dvd hrad_dvd _)
  tfae_finish

/-- Over a field `k` with an algebraically closed extension `Ω`, a nonzero polynomial `p : k[X]`
divides some power of `q : k[X]` if and only if `q` vanishes at every root of `p` in `Ω`. -/
theorem exists_dvd_pow_iff_forall_aeval_eq_zero (Ω : Type*) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {p q : k[X]} (hp : p ≠ 0) :
    (∃ m : ℕ, p ∣ q ^ m) ↔ ∀ α : Ω, aeval α p = 0 → aeval α q = 0 :=
  (exists_dvd_pow_tfae (q := q) Ω hp).out 1 3

/-- Over a field `k` with an algebraically closed extension `Ω`, a nonzero polynomial `p : k[X]`
divides `q ^ p.natDegree` if and only if `q` vanishes at every root of `p` in `Ω`. -/
theorem dvd_pow_natDegree_iff_forall_aeval_eq_zero (Ω : Type*) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {p q : k[X]} (hp : p ≠ 0) :
    p ∣ q ^ p.natDegree ↔ ∀ α : Ω, aeval α p = 0 → aeval α q = 0 :=
  (exists_dvd_pow_tfae (q := q) Ω hp).out 2 3

end Nullstellensatz

/-! ### Resultant root-product formulas and geometric common-root criteria -/

section Resultant

variable {k : Type*} [Field k]

/-- Over a field `k` with an algebraically closed extension `Ω`, the image of `f.resultant g` in
`Ω` equals `f.leadingCoeff ^ g.natDegree` times the product of `aeval α g` over `f.aroots Ω`
(counted with multiplicity). The identity holds for all `f, g : k[X]`, including `0`. -/
theorem algebraMap_resultant_eq_prod_aroots_aeval {Ω : Type*} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (f g : k[X]) :
    algebraMap k Ω (f.resultant g) =
      algebraMap k Ω f.leadingCoeff ^ g.natDegree *
        ((f.aroots Ω).map fun α ↦ aeval α g).prod := by
  rw [← resultant_map_map f g f.natDegree g.natDegree (algebraMap k Ω)]
  have hdegf : (f.map (algebraMap k Ω)).natDegree = f.natDegree := natDegree_map (algebraMap k Ω)
  have hdegg : (g.map (algebraMap k Ω)).natDegree ≤ g.natDegree :=
    (natDegree_map (algebraMap k Ω)).le
  have hres := resultant_eq_prod_eval (f.map (algebraMap k Ω)) (g.map (algebraMap k Ω))
    g.natDegree hdegg (IsAlgClosed.splits _)
  rw [hdegf] at hres
  rw [hres, leadingCoeff_map_of_injective (algebraMap k Ω).injective, aroots_def]
  congr 2
  exact Multiset.map_congr rfl fun α _ ↦ eval_map_algebraMap g α

/-- Over a field `k` with an algebraically closed extension `Ω`, the image of `f.resultant g` in
`Ω` equals `f.leadingCoeff ^ g.natDegree * g.leadingCoeff ^ f.natDegree` times the product of
root differences `α - β` over `α ∈ f.aroots Ω` and `β ∈ g.aroots Ω` (counted with multiplicity).
The identity holds for all `f, g : k[X]`, including `0`. -/
theorem algebraMap_resultant_eq_prod_aroots_sub {Ω : Type*} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (f g : k[X]) :
    algebraMap k Ω (f.resultant g) =
      algebraMap k Ω f.leadingCoeff ^ g.natDegree *
        algebraMap k Ω g.leadingCoeff ^ f.natDegree *
        ((f.aroots Ω).map fun α ↦ ((g.aroots Ω).map fun β ↦ α - β).prod).prod := by
  rw [algebraMap_resultant_eq_prod_aroots_aeval]
  have hgeval : ∀ α : Ω, aeval α g =
      algebraMap k Ω g.leadingCoeff * ((g.aroots Ω).map fun β ↦ α - β).prod := fun α ↦ by
    rw [← eval_map_algebraMap, (IsAlgClosed.splits (g.map (algebraMap k Ω))).eval_eq_prod_roots α,
      leadingCoeff_map_of_injective (algebraMap k Ω).injective, aroots_def]
  simp_rw [hgeval]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    IsAlgClosed.card_aroots_eq_natDegree, mul_assoc]

/-- **Geometric common-root criterion for the resultant**: for nonzero polynomials `f, g : k[X]`
over a field `k` and any algebraically closed extension `Ω / k`, `f.resultant g = 0` if and only
if `f` and `g` share a common root in `Ω`. -/
theorem resultant_eq_zero_iff_exists_common_aroot (Ω : Type*) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {f g : k[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    f.resultant g = 0 ↔ ∃ α : Ω, aeval α f = 0 ∧ aeval α g = 0 := by
  have hflc : algebraMap k Ω f.leadingCoeff ^ g.natDegree ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero_iff (algebraMap k Ω) (algebraMap k Ω).injective).mpr
      (leadingCoeff_ne_zero.mpr hf))
  have hglc : algebraMap k Ω g.leadingCoeff ^ f.natDegree ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero_iff (algebraMap k Ω) (algebraMap k Ω).injective).mpr
      (leadingCoeff_ne_zero.mpr hg))
  rw [← map_eq_zero_iff (algebraMap k Ω) (algebraMap k Ω).injective,
    algebraMap_resultant_eq_prod_aroots_sub,
    mul_eq_zero, mul_eq_zero, or_iff_right hflc, or_iff_right hglc, Multiset.prod_eq_zero_iff]
  constructor
  · intro h0
    obtain ⟨α, hα, hβprod⟩ := Multiset.mem_map.mp h0
    obtain ⟨β, hβ, hsub⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hβprod)
    obtain rfl : α = β := sub_eq_zero.mp hsub
    exact ⟨α, (mem_aroots.mp hα).2, (mem_aroots.mp hβ).2⟩
  · rintro ⟨α, hαf, hαg⟩
    refine Multiset.mem_map.mpr ⟨α, mem_aroots.mpr ⟨hf, hαf⟩, ?_⟩
    exact Multiset.prod_eq_zero_iff.mpr
      (Multiset.mem_map.mpr ⟨α, mem_aroots.mpr ⟨hg, hαg⟩, sub_self α⟩)

/-- For nonzero polynomials `f, g : k[X]` over a field `k` and any algebraically closed extension
`Ω / k`, `f.resultant g ≠ 0` if and only if `f.rootSet Ω` and `g.rootSet Ω` are disjoint. -/
theorem resultant_ne_zero_iff_disjoint_rootSet (Ω : Type*) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {f g : k[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    f.resultant g ≠ 0 ↔ Disjoint (f.rootSet Ω) (g.rootSet Ω) := by
  rw [ne_eq, resultant_eq_zero_iff_exists_common_aroot Ω hf hg, Set.disjoint_left]
  simp [mem_rootSet_of_ne hf, mem_rootSet_of_ne hg, not_exists, not_and]

end Resultant

/-! ### Logarithmic derivative and complete partial fraction decomposition -/

section PartialFractionsField

variable {K : Type*} [Field K]

private theorem degree_sum_mul_erase_lt {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {g r : ι → K[X]} (hg : ∀ i ∈ s, (g i).Monic)
    (hr : ∀ i ∈ s, (r i).degree < (g i).degree) :
    (∑ i ∈ s, r i * ∏ k ∈ s.erase i, g k).degree < (∏ i ∈ s, g i).degree := by
  have hpm : (∏ i ∈ s, g i).Monic := monic_prod_of_monic s g hg
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff ?_).mpr fun i hi ↦ ?_)
  · exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hpm.ne_zero)
  · rw [← Finset.mul_prod_erase s g hi, mul_comm (g i), (hg i hi).degree_mul]
    have hme : (∏ k ∈ s.erase i, g k).Monic :=
      monic_prod_of_monic _ g fun k hk ↦ hg k (Finset.mem_of_mem_erase hk)
    refine (degree_mul_le (r i) _).trans_lt ?_
    rw [add_comm, WithBot.add_lt_add_iff_left (degree_ne_bot.mpr hme.ne_zero)]
    exact hr i hi

private theorem eval_divByMonic_X_sub_C_self (q : K[X]) (a : K) :
    (q /ₘ (X - C a)).eval a = q.derivative.eval a := by
  simpa using
    congrArg (eval a) (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative q a)

private theorem eval_divByMonic_X_sub_C_of_ne {q : K[X]} {a b : K} (ha : q.IsRoot a)
    (hb : q.IsRoot b) (hab : a ≠ b) :
    (q /ₘ (X - C b)).eval a = 0 := by
  have heval := congrArg (eval a) (mul_divByMonic_eq_iff_isRoot.mpr hb)
  simp only [eval_mul, eval_sub, eval_X, eval_C, ha.eq_zero] at heval
  exact (mul_eq_zero.mp heval).resolve_left (sub_ne_zero.mpr hab)

private theorem eval_sum_mul_divByMonic_X_sub_C {q : K[X]} (hq : q ≠ 0)
    (r : q.rootSet K → K[X]) (a : q.rootSet K) :
    (∑ b : q.rootSet K, r b * (q /ₘ (X - C (b : K)))).eval (a : K) =
      (r a).eval (a : K) * q.derivative.eval (a : K) := by
  classical
  have ha : q.IsRoot (a : K) := by simpa [IsRoot.def] using (mem_rootSet_of_ne hq).mp a.property
  rw [eval_finsetSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hrest : ∑ b ∈ Finset.univ.erase a,
      (r b * (q /ₘ (X - C (b : K)))).eval (a : K) = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hba : (a : K) ≠ (b : K) := Subtype.coe_injective.ne (Finset.mem_erase.mp hb).1.symm
    have hb_root : q.IsRoot (b : K) := by
      simpa [IsRoot.def] using (mem_rootSet_of_ne hq).mp b.property
    rw [eval_mul, eval_divByMonic_X_sub_C_of_ne ha hb_root hba, mul_zero]
  rw [hrest, add_zero, eval_mul, eval_divByMonic_X_sub_C_self]

private theorem eval_derivative_ne_zero_of_separable {q : K[X]} (hsep : q.Separable)
    {a : K} (ha : q.IsRoot a) :
    q.derivative.eval a ≠ 0 := by
  obtain ⟨u, v, huv⟩ := hsep
  intro hda
  have h1 := congrArg (eval a) huv
  simp [ha.eq_zero, hda] at h1

private theorem rootMultiplicity_eq_one_of_separable {q : K[X]} (hq : q ≠ 0) (hsep : q.Separable)
    (a : q.rootSet K) :
    q.rootMultiplicity (a : K) = 1 := by
  classical
  have ha : q.IsRoot (a : K) := by simpa [IsRoot.def] using (mem_rootSet_of_ne hq).mp a.property
  have hpos : 1 ≤ q.rootMultiplicity (a : K) := (rootMultiplicity_pos hq).mpr ha
  have hle : q.rootMultiplicity (a : K) ≤ 1 := by
    rw [← count_roots]
    exact Multiset.nodup_iff_count_le_one.mp (nodup_roots hsep) (a : K)
  omega

/-- **Rational partial fraction evaluation identity**: over any field `K`, whenever `p` decomposes
as `∑ a : q.rootSet K, r a * (q /ₘ (X - C a) ^ q.rootMultiplicity a)`, evaluating `p / q` at any
point `z : K` with `q.eval z ≠ 0` gives
`∑ a : q.rootSet K, (r a).eval z / (z - a) ^ q.rootMultiplicity a`. -/
theorem eval_div_eval_eq_sum_rootSet_pow {p q : K[X]} {r : q.rootSet K → K[X]}
    (hp : p = ∑ a : q.rootSet K, r a * (q /ₘ ((X - C (a : K)) ^ q.rootMultiplicity (a : K))))
    {z : K} (hz : q.eval z ≠ 0) :
    p.eval z / q.eval z =
      ∑ a : q.rootSet K, (r a).eval z / (z - (a : K)) ^ q.rootMultiplicity (a : K) := by
  rw [hp, eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  set m := q.rootMultiplicity (a : K)
  have hmon : ((X - C (a : K)) ^ m).Monic := (monic_X_sub_C (a : K)).pow m
  have hmod : q %ₘ ((X - C (a : K)) ^ m) = 0 :=
    (modByMonic_eq_zero_iff_dvd hmon).mpr (pow_rootMultiplicity_dvd q (a : K))
  have hmul : (X - C (a : K)) ^ m * (q /ₘ ((X - C (a : K)) ^ m)) = q := by
    have hdiv := modByMonic_add_div q ((X - C (a : K)) ^ m)
    rwa [hmod, zero_add] at hdiv
  have heval : (z - (a : K)) ^ m * (q /ₘ ((X - C (a : K)) ^ m)).eval z = q.eval z := by
    simpa [eval_mul, eval_pow, eval_sub, eval_X, eval_C] using congrArg (eval z) hmul
  have hquot_ne : (q /ₘ ((X - C (a : K)) ^ m)).eval z ≠ 0 :=
    fun hq0 ↦ hz (by rw [← heval, hq0, mul_zero])
  rw [eval_mul, ← heval, mul_div_mul_right _ _ hquot_ne]

end PartialFractionsField

section PartialFractionsAlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- **Logarithmic derivative expansion** over an algebraically closed field `K`: at every point
`z : K` with `p.eval z ≠ 0`, `p.derivative.eval z / p.eval z` equals the sum over distinct roots
`a : p.rootSet K` of `(p.rootMultiplicity a : K) / (z - a)`. -/
theorem eval_derivative_div_eval_eq_sum_rootSet {p : K[X]} {z : K} (hz : p.eval z ≠ 0) :
    p.derivative.eval z / p.eval z =
      ∑ a : p.rootSet K, (p.rootMultiplicity (a : K) : K) / (z - (a : K)) := by
  classical
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hz,
    Finset.sum_multiset_map_count, ← Finset.sum_coe_sort p.roots.toFinset]
  refine (Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun x ↦ by simp [rootSet_def, aroots_def]) _ _ fun a ↦ ?_).symm
  simp [count_roots, nsmul_eq_mul, div_eq_mul_inv]

private theorem eq_C_leadingCoeff_mul_prod_rootSet_pow (q : K[X]) :
    q = C q.leadingCoeff *
      ∏ a : q.rootSet K, (X - C (a : K)) ^ q.rootMultiplicity (a : K) := by
  classical
  conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots]
  congr 1
  rw [Finset.prod_multiset_map_count, ← Finset.prod_coe_sort q.roots.toFinset]
  refine Fintype.prod_equiv
    (Equiv.subtypeEquivRight fun x ↦ by simp [rootSet_def, aroots_def]) _ _ fun a ↦ ?_
  simp [count_roots]

private theorem divByMonic_rootMultiplicity_eq {q : K[X]} [DecidableEq (q.rootSet K)]
    (a : q.rootSet K) :
    let g : q.rootSet K → K[X] := fun b ↦ (X - C (b : K)) ^ q.rootMultiplicity (b : K)
    q /ₘ g a = C q.leadingCoeff * ∏ b ∈ (Finset.univ : Finset (q.rootSet K)).erase a, g b := by
  intro g
  have hfac : q = g a * (C q.leadingCoeff * ∏ b ∈ Finset.univ.erase a, g b) := by
    conv_lhs => rw [eq_C_leadingCoeff_mul_prod_rootSet_pow q]
    change C q.leadingCoeff * ∏ b ∈ Finset.univ, g b = _
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ a)]
    ring
  conv_lhs => rw [hfac]
  exact mul_divByMonic_cancel_left _ ((monic_X_sub_C (a : K)).pow _)

/-- **Complete partial fraction decomposition** over an algebraically closed field `K`: for any
`p, q : K[X]` with `q ≠ 0` and `p.degree < q.degree`, there exists a unique family of numerator
polynomials `r : q.rootSet K → K[X]` with `(r a).degree < q.rootMultiplicity a` for each root `a`
such that `p = ∑ a : q.rootSet K, r a * (q /ₘ (X - C a) ^ q.rootMultiplicity a)`. -/
theorem existsUnique_partial_fractions {p q : K[X]} (hq : q ≠ 0) (hpq : p.degree < q.degree) :
    ∃! r : q.rootSet K → K[X],
      (∀ a : q.rootSet K, (r a).degree < (q.rootMultiplicity (a : K) : WithBot ℕ)) ∧
        p = ∑ a : q.rootSet K, r a * (q /ₘ ((X - C (a : K)) ^ q.rootMultiplicity (a : K))) := by
  classical
  let s : Finset (q.rootSet K) := Finset.univ
  let g : q.rootSet K → K[X] := fun a ↦ (X - C (a : K)) ^ q.rootMultiplicity (a : K)
  have hg_mon : ∀ a ∈ s, (g a).Monic := fun a _ ↦ (monic_X_sub_C (a : K)).pow _
  have hg_deg : ∀ a : q.rootSet K, (g a).degree = (q.rootMultiplicity (a : K) : WithBot ℕ) := by
    intro a
    simp [g]
  have hg_cop : Set.Pairwise (s : Set (q.rootSet K)) fun a b ↦ IsCoprime (g a) (g b) :=
    fun a _ b _ hab ↦ (pairwise_coprime_X_sub_C Subtype.coe_injective hab).pow
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hP_deg : (∏ a ∈ s, g a).degree = q.degree := by
    conv_rhs => rw [eq_C_leadingCoeff_mul_prod_rootSet_pow q]
    exact (degree_C_mul hlc).symm
  obtain ⟨quo, r, hr, hdecomp⟩ :=
    eq_quo_mul_prod_add_sum_rem_mul_prod (C q.leadingCoeff⁻¹ * p) hg_mon hg_cop
  have hquo : quo = 0 := by
    by_contra hquo0
    have hlt_lhs : (C q.leadingCoeff⁻¹ * p).degree < (∏ a ∈ s, g a).degree := by
      rw [hP_deg, degree_C_mul (inv_ne_zero hlc)]
      exact hpq
    have hlt_sum : (∑ a ∈ s, r a * ∏ b ∈ s.erase a, g b).degree < (∏ a ∈ s, g a).degree :=
      degree_sum_mul_erase_lt hg_mon hr
    have hsub_eq : quo * ∏ a ∈ s, g a =
        C q.leadingCoeff⁻¹ * p - ∑ a ∈ s, r a * ∏ b ∈ s.erase a, g b :=
      eq_sub_of_add_eq hdecomp.symm
    have hlt_prod : (quo * ∏ a ∈ s, g a).degree < (∏ a ∈ s, g a).degree :=
      hsub_eq ▸ (degree_sub_le _ _).trans_lt (max_lt hlt_lhs hlt_sum)
    have hge_prod : (∏ a ∈ s, g a).degree ≤ (quo * ∏ a ∈ s, g a).degree := by
      rw [degree_mul, degree_eq_natDegree hquo0]
      exact le_add_of_nonneg_left (WithBot.coe_nonneg.mpr (Nat.zero_le _))
    exact hlt_prod.not_ge hge_prod
  have hp_sum : ∀ r' : q.rootSet K → K[X],
      (∑ a ∈ s, r' a * (q /ₘ g a)) =
        C q.leadingCoeff * ∑ a ∈ s, r' a * ∏ b ∈ s.erase a, g b := fun r' ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [divByMonic_rootMultiplicity_eq a]
    ring
  refine ⟨r, ⟨fun a ↦ hg_deg a ▸ hr a (Finset.mem_univ a), ?_⟩, ?_⟩
  · rw [hquo, zero_mul, zero_add] at hdecomp
    change p = ∑ a ∈ s, r a * (q /ₘ g a)
    rw [hp_sum r, ← hdecomp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]
  · rintro r' ⟨hr', hpr'⟩
    have hsum_eq :
        0 * (∏ a ∈ s, g a) + ∑ a ∈ s, r' a * ∏ b ∈ s.erase a, g b =
          0 * (∏ a ∈ s, g a) + ∑ a ∈ s, r a * ∏ b ∈ s.erase a, g b := by
      simp only [zero_mul, zero_add]
      have hmul : C q.leadingCoeff * ∑ a ∈ s, r' a * ∏ b ∈ s.erase a, g b =
          C q.leadingCoeff * ∑ a ∈ s, r a * ∏ b ∈ s.erase a, g b := by
        rw [← hp_sum r']
        change ∑ a, r' a * (q /ₘ g a) = _
        rw [← hpr']
        rw [hquo, zero_mul, zero_add] at hdecomp
        rw [← hdecomp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]
      exact mul_left_cancel₀ (C_ne_zero.mpr hlc) hmul
    have hunique := (quo_mul_prod_add_sum_rem_mul_prod_unique hg_mon hg_cop
      (fun a _ ↦ (hg_deg a).symm ▸ hr' a) hr hsum_eq).2
    exact _root_.funext fun a ↦ hunique a (Finset.mem_univ a)

/-- Over an algebraically closed field `K`, a family `r : q.rootSet K → K[X]` satisfies the
pointwise rational expansion of `p.eval z / q.eval z` away from the roots of `q ≠ 0` if and only
if `p = ∑ a : q.rootSet K, r a * (q /ₘ (X - C a) ^ q.rootMultiplicity a)`. -/
theorem forall_eval_div_eq_sum_rootSet_pow_iff {p q : K[X]} (hq : q ≠ 0)
    {r : q.rootSet K → K[X]} :
    (∀ z : K, q.eval z ≠ 0 →
      p.eval z / q.eval z =
        ∑ a : q.rootSet K, (r a).eval z / (z - (a : K)) ^ q.rootMultiplicity (a : K)) ↔
      p = ∑ a : q.rootSet K, r a * (q /ₘ ((X - C (a : K)) ^ q.rootMultiplicity (a : K))) := by
  refine ⟨fun heval ↦ ?_, fun hp _ hz ↦ eval_div_eval_eq_sum_rootSet_pow hp hz⟩
  let P : K[X] :=
    ∑ a : q.rootSet K, r a * (q /ₘ ((X - C (a : K)) ^ q.rootMultiplicity (a : K)))
  have hPq : (p - P) * q = 0 := by
    apply Polynomial.funext
    intro z
    rw [eval_mul, eval_sub, eval_zero]
    by_cases hz : q.eval z = 0
    · rw [hz, mul_zero]
    · have hdiv : p.eval z / q.eval z = P.eval z / q.eval z :=
        (heval z hz).trans (eval_div_eval_eq_sum_rootSet_pow (p := P) rfl hz).symm
      rw [(div_left_inj₀ hz).mp hdiv, sub_self, zero_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hPq).resolve_right hq)

/-- **Lagrange polynomial partial fraction formula** for simple poles: if `q : K[X]` is nonzero
and separable and `p.degree < q.degree`, then
`p = ∑ a : q.rootSet K, C (p.eval a / q.derivative.eval a) * (q /ₘ (X - C a))`. -/
theorem eq_sum_rootSet_lagrange {p q : K[X]} (hq : q ≠ 0) (hsep : q.Separable)
    (hpq : p.degree < q.degree) :
    p = ∑ a : q.rootSet K,
      C (p.eval (a : K) / q.derivative.eval (a : K)) * (q /ₘ (X - C (a : K))) := by
  obtain ⟨r, ⟨hr_deg, hp_eq⟩, _⟩ := existsUnique_partial_fractions hq hpq
  have hm1 : ∀ a : q.rootSet K, q.rootMultiplicity (a : K) = 1 :=
    rootMultiplicity_eq_one_of_separable hq hsep
  have hp_eq1 : p = ∑ b : q.rootSet K, r b * (q /ₘ (X - C (b : K))) := by simpa [hm1] using hp_eq
  have hr_eq : ∀ a : q.rootSet K, r a = C (p.eval (a : K) / q.derivative.eval (a : K)) := by
    intro a
    have ha : q.IsRoot (a : K) := by simpa [IsRoot.def] using (mem_rootSet_of_ne hq).mp a.property
    have hda : q.derivative.eval (a : K) ≠ 0 := eval_derivative_ne_zero_of_separable hsep ha
    have hdeg1 : (r a).degree < 1 := by simpa [hm1 a] using hr_deg a
    have hrC : r a = C ((r a).eval (a : K)) := by
      rcases eq_or_ne (r a) 0 with hr0 | hr0
      · simp [hr0]
      · have hnd : (r a).natDegree < 1 := by
          rw [degree_eq_natDegree hr0] at hdeg1
          exact_mod_cast hdeg1
        rw [eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp hnd)]
        simp
    have heval_p : p.eval (a : K) = (r a).eval (a : K) * q.derivative.eval (a : K) := by
      rw [hp_eq1, eval_sum_mul_divByMonic_X_sub_C hq r a]
    rw [hrC, heval_p, mul_div_cancel_right₀ _ hda]
  conv_lhs => rw [hp_eq1]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hr_eq a]

/-- **Lagrange rational partial fraction expansion** for simple poles: if `q : K[X]` is nonzero
and separable, `p.degree < q.degree`, and `q.eval z ≠ 0`, then
`p.eval z / q.eval z = ∑ a : q.rootSet K, (p.eval a / q.derivative.eval a) / (z - a)`. -/
theorem eval_div_eval_eq_sum_rootSet {p q : K[X]} (hq : q ≠ 0) (hsep : q.Separable)
    (hpq : p.degree < q.degree) {z : K} (hz : q.eval z ≠ 0) :
    p.eval z / q.eval z =
      ∑ a : q.rootSet K, (p.eval (a : K) / q.derivative.eval (a : K)) / (z - (a : K)) := by
  have hm1 : ∀ a : q.rootSet K, q.rootMultiplicity (a : K) = 1 :=
    rootMultiplicity_eq_one_of_separable hq hsep
  have hp' : p = ∑ a : q.rootSet K,
      C (p.eval (a : K) / q.derivative.eval (a : K)) *
        (q /ₘ ((X - C (a : K)) ^ q.rootMultiplicity (a : K))) := by
    simpa [hm1] using eq_sum_rootSet_lagrange hq hsep hpq
  simpa [hm1] using eval_div_eval_eq_sum_rootSet_pow hp' hz

/-- **Residue uniqueness for simple-pole partial fractions**: if `q : K[X]` is nonzero and
separable over an algebraically closed field `K`, and a family `c : q.rootSet K → K` satisfies
`p.eval z / q.eval z = ∑ a : q.rootSet K, c a / (z - a)` at every `z : K` with `q.eval z ≠ 0`,
then `c a = p.eval a / q.derivative.eval a` for every `a : q.rootSet K`. -/
theorem eq_eval_div_derivative_of_forall_eval_div_eq {p q : K[X]} (hq : q ≠ 0)
    (hsep : q.Separable) {c : q.rootSet K → K}
    (hc : ∀ z : K, q.eval z ≠ 0 →
      p.eval z / q.eval z = ∑ a : q.rootSet K, c a / (z - (a : K)))
    (a : q.rootSet K) :
    c a = p.eval (a : K) / q.derivative.eval (a : K) := by
  have hm1 : ∀ b : q.rootSet K, q.rootMultiplicity (b : K) = 1 :=
    rootMultiplicity_eq_one_of_separable hq hsep
  have hp_eq : p = ∑ b : q.rootSet K, C (c b) * (q /ₘ (X - C (b : K))) := by
    have hpow : ∀ z : K, q.eval z ≠ 0 → p.eval z / q.eval z =
        ∑ b : q.rootSet K, (C (c b)).eval z / (z - (b : K)) ^ q.rootMultiplicity (b : K) :=
      fun z hz ↦ by simpa [hm1] using hc z hz
    simpa [hm1] using (forall_eval_div_eq_sum_rootSet_pow_iff hq).mp hpow
  have ha : q.IsRoot (a : K) := by simpa [IsRoot.def] using (mem_rootSet_of_ne hq).mp a.property
  have hda : q.derivative.eval (a : K) ≠ 0 := eval_derivative_ne_zero_of_separable hsep ha
  have heval_a : p.eval (a : K) = c a * q.derivative.eval (a : K) := by
    simpa [eval_C] using (congrArg (eval (a : K)) hp_eq).trans
      (eval_sum_mul_divByMonic_X_sub_C hq (fun b ↦ C (c b)) a)
  rw [heval_a, mul_div_cancel_right₀ _ hda]

end PartialFractionsAlgClosed

/-! ### Positive and negative characteristic witnesses -/

section Witnesses

private theorem separable_X_sq_sub_one_complex : (X ^ 2 - 1 : ℂ[X]).Separable := by
  simpa using separable_X_pow_sub_C (1 : ℂ) (by norm_num : (2 : ℂ) ≠ 0) one_ne_zero

/-- Over `ℂ`, `X ^ 2 - 1` equals its own radical polynomial. -/
theorem radicalPoly_X_sq_sub_one_complex :
    (X ^ 2 - 1 : ℂ[X]).radicalPoly = X ^ 2 - 1 := by
  have hmon : (X ^ 2 - 1 : ℂ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℂ) two_ne_zero
  exact hmon.radicalPoly_eq_self_iff.mpr separable_X_sq_sub_one_complex

/-- Over `ℂ`, `(X ^ 2 - 1).radicalPoly` has natural degree `2`. -/
theorem natDegree_radicalPoly_X_sq_sub_one_complex :
    (X ^ 2 - 1 : ℂ[X]).radicalPoly.natDegree = 2 := by
  rw [radicalPoly_X_sq_sub_one_complex]
  simpa using natDegree_X_pow_sub_C (n := 2) (a := (1 : ℂ))

private theorem X_sq_sub_one_eq_X_add_one_sq_algClosure_zmod_two :
    (X ^ 2 - 1 : (AlgebraicClosure (ZMod 2))[X]) = (X + 1) ^ 2 := by
  have : CharP (AlgebraicClosure (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2
  have : CharP (AlgebraicClosure (ZMod 2))[X] 2 :=
    charP_of_injective_algebraMap (R := AlgebraicClosure (ZMod 2)) Polynomial.C_injective 2
  have h2 : (2 : (AlgebraicClosure (ZMod 2))[X]) = 0 := by
    simpa using (CharP.cast_eq_zero (AlgebraicClosure (ZMod 2))[X] 2)
  calc (X ^ 2 - 1 : (AlgebraicClosure (ZMod 2))[X])
      = (X + 1) ^ 2 - 2 * (X + 1) := by ring
    _ = (X + 1) ^ 2 - 0 * (X + 1) := by rw [h2]
    _ = (X + 1) ^ 2 := by ring

private theorem not_separable_X_sq_sub_one_algClosure_zmod_two :
    ¬ (X ^ 2 - 1 : (AlgebraicClosure (ZMod 2))[X]).Separable := by
  rw [X_sq_sub_one_eq_X_add_one_sq_algClosure_zmod_two]
  intro hsep
  have hsq : Squarefree ((X + 1 : (AlgebraicClosure (ZMod 2))[X]) ^ 2) := hsep.squarefree
  rw [sq] at hsq
  have hdeg := natDegree_eq_zero_of_isUnit (hsq _ dvd_rfl)
  have h1 : (X + 1 : (AlgebraicClosure (ZMod 2))[X]).natDegree = 1 := by simp
  omega

/-- Over `AlgebraicClosure (ZMod 2)`, `(X ^ 2 - 1).radicalPoly = X + 1`. -/
theorem radicalPoly_X_sq_sub_one_algClosure_zmod_two :
    (X ^ 2 - 1 : (AlgebraicClosure (ZMod 2))[X]).radicalPoly = X + 1 := by
  symm
  have hm1 : (X + 1 : (AlgebraicClosure (ZMod 2))[X]).Monic := by
    simpa using monic_X_add_C (1 : AlgebraicClosure (ZMod 2))
  have hsep : (X + 1 : (AlgebraicClosure (ZMod 2))[X]).Separable := by
    simpa using separable_X_add_C (1 : AlgebraicClosure (ZMod 2))
  refine eq_radicalPoly_iff.mpr ⟨hm1, hsep.squarefree, ?_⟩
  rw [X_sq_sub_one_eq_X_add_one_sq_algClosure_zmod_two]
  ext x
  rw [hm1.mem_rootSet, (hm1.pow 2).mem_rootSet, map_pow, sq_eq_zero_iff]

/-- Over `AlgebraicClosure (ZMod 2)`, `(X ^ 2 - 1).radicalPoly` has natural degree `1`. -/
theorem natDegree_radicalPoly_X_sq_sub_one_algClosure_zmod_two :
    (X ^ 2 - 1 : (AlgebraicClosure (ZMod 2))[X]).radicalPoly.natDegree = 1 := by
  rw [radicalPoly_X_sq_sub_one_algClosure_zmod_two]
  simp

/-- Characteristic-`0` versus characteristic-`2` contrast witness: over `ℂ`, `X ^ 2 - 1` is
separable and equals its radical polynomial of natural degree `2`, whereas over
`AlgebraicClosure (ZMod 2)`, `X ^ 2 - 1` is inseparable, its radical polynomial collapses to
`X + 1` of natural degree `1`, and `X ^ 2 - 1` divides `(X + 1) ^ 2` (matching `natDegree = 2` in
the univariate Nullstellensatz) while failing to divide `X + 1`. -/
theorem radicalPoly_X_sq_sub_one_char_zero_and_two_witness :
    (X ^ 2 - 1 : ℂ[X]).Separable ∧
      (X ^ 2 - 1 : ℂ[X]).radicalPoly = X ^ 2 - 1 ∧
      (X ^ 2 - 1 : ℂ[X]).radicalPoly.natDegree = 2 ∧
      ¬ (X ^ 2 - 1 : (AlgebraicClosure (ZMod 2))[X]).Separable ∧
      (X ^ 2 - 1 : (AlgebraicClosure (ZMod 2))[X]).radicalPoly = X + 1 ∧
      (X ^ 2 - 1 : (AlgebraicClosure (ZMod 2))[X]).radicalPoly.natDegree = 1 ∧
      ((X ^ 2 - 1 : (AlgebraicClosure (ZMod 2))[X]) ∣ (X + 1) ^ 2) ∧
      ¬ ((X ^ 2 - 1 : (AlgebraicClosure (ZMod 2))[X]) ∣ X + 1) := by
  refine ⟨separable_X_sq_sub_one_complex, radicalPoly_X_sq_sub_one_complex,
    natDegree_radicalPoly_X_sq_sub_one_complex, not_separable_X_sq_sub_one_algClosure_zmod_two,
    radicalPoly_X_sq_sub_one_algClosure_zmod_two,
    natDegree_radicalPoly_X_sq_sub_one_algClosure_zmod_two,
    by rw [X_sq_sub_one_eq_X_add_one_sq_algClosure_zmod_two], fun hdvd ↦ ?_⟩
  have hne : (X + 1 : (AlgebraicClosure (ZMod 2))[X]) ≠ 0 :=
    (by simpa using monic_X_add_C (1 : AlgebraicClosure (ZMod 2)) :
      (X + 1 : (AlgebraicClosure (ZMod 2))[X]).Monic).ne_zero
  have hle := natDegree_le_of_dvd hdvd hne
  have hdeg2 : (X ^ 2 - 1 : (AlgebraicClosure (ZMod 2))[X]).natDegree = 2 := by
    simpa using natDegree_X_pow_sub_C (n := 2) (a := (1 : AlgebraicClosure (ZMod 2)))
  have hdeg1 : (X + 1 : (AlgebraicClosure (ZMod 2))[X]).natDegree = 1 := by simp
  omega

end Witnesses

end Polynomial
