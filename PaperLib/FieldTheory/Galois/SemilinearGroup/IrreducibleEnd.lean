module

public import Mathlib.RingTheory.AdjoinRoot

import TauCeti.Data.ZMod.OrderOf

/-!
# Multiplicative Embedding Degree and Irreducible Finite-Order Endomorphisms

This module develops the multiplicative embedding degree (`PaperLib.FiniteField.IsEmbeddingDegree`
and `PaperLib.FiniteField.embeddingDegree`) and the spectral and dimension theory of irreducible
linear endomorphisms (`PaperLib.SemilinearGroup.IsIrreducibleEnd`). All results are proved
unconditionally under standard Lean axioms:

1. **Multiplicative embedding degree**: uniqueness, concrete positive and negative witnesses,
   characterization as `orderOf (q : ZMod r)` for coprime bases via
   `ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd`, and basic evaluation identities for
   `PaperLib.FiniteField.embeddingDegree`.
2. **Irreducible linear endomorphisms and Krylov minimal-polynomial bases**: equivalence with
   triviality of `Module.End.invtSubmodule`, transport along intertwining linear equivalences,
   surjectivity and minimal-polynomial kernel generation for the cyclic evaluation map
   `PaperLib.SemilinearGroup.aevalLinearMap`, irreducibility of `minpoly F T`, the explicit Krylov
   basis `PaperLib.SemilinearGroup.minpolyBasis`, and equality of `Module.finrank F V` with
   `(minpoly F T).natDegree`.
3. **Finite-order operators over finite fields**: equality of the multiplicative order of the
   canonical root in `AdjoinRoot (minpoly F T)` with `orderOf T`, and identification of both
   `Module.finrank F V` and `(minpoly F T).natDegree` with
   `PaperLib.FiniteField.embeddingDegree` over finite fields (formulated for both `Fintype.card F`
   and `Nat.card F`).

## Main declarations

- `PaperLib.FiniteField.IsEmbeddingDegree`, `PaperLib.FiniteField.IsEmbeddingDegree.unique`,
  `PaperLib.FiniteField.isEmbeddingDegree_two_three_two`,
  `PaperLib.FiniteField.not_isEmbeddingDegree_two_three_one`,
  `PaperLib.FiniteField.isEmbeddingDegree_one_right`,
  `PaperLib.FiniteField.isEmbeddingDegree_orderOf_zmod`: relational specification of the
  multiplicative embedding degree, uniqueness, witnesses, and $\mathbb{Z}/r\mathbb{Z}$ order
  characterization.
- `PaperLib.FiniteField.embeddingDegree`,
  `PaperLib.FiniteField.IsEmbeddingDegree.embeddingDegree_eq`,
  `PaperLib.FiniteField.isEmbeddingDegree_embeddingDegree`,
  `PaperLib.FiniteField.embeddingDegree_zero_left`,
  `PaperLib.FiniteField.embeddingDegree_one_right`,
  `PaperLib.FiniteField.embeddingDegree_eq_orderOf_zmod`: functional multiplicative embedding
  degree and evaluation API.
- `PaperLib.SemilinearGroup.IsIrreducibleEnd`,
  `PaperLib.SemilinearGroup.isIrreducibleEnd_iff_invtSubmodule`,
  `PaperLib.SemilinearGroup.IsIrreducibleEnd.of_equiv`,
  `PaperLib.SemilinearGroup.isIrreducibleEnd_congr`,
  `PaperLib.SemilinearGroup.isIrreducibleEnd_id`,
  `PaperLib.SemilinearGroup.not_isIrreducibleEnd_id_prod`: irreducibility predicate on
  $T \in \mathrm{End}_F(V)$, `Module.End.invtSubmodule` bridge, equivalence invariance, and
  nontrivial positive and negative witnesses.
- `PaperLib.SemilinearGroup.aevalLinearMap`,
  `PaperLib.SemilinearGroup.IsIrreducibleEnd.aevalLinearMap_surjective`,
  `PaperLib.SemilinearGroup.IsIrreducibleEnd.aevalLinearMap_eq_zero_iff`,
  `PaperLib.SemilinearGroup.IsIrreducibleEnd.ker_aevalLinearMap_eq_span_minpoly`,
  `PaperLib.SemilinearGroup.isIntegral_of_orderOf_eq`,
  `PaperLib.SemilinearGroup.IsIrreducibleEnd.irreducible_minpoly`: cyclic evaluation linear map,
  kernel generation by `minpoly F T`, integrality of finite-order operators, and irreducibility of
  `minpoly F T`.
- `PaperLib.SemilinearGroup.linearIndependent_minpolyBasis`,
  `PaperLib.SemilinearGroup.top_le_span_minpolyBasis`,
  `PaperLib.SemilinearGroup.minpolyBasis`,
  `PaperLib.SemilinearGroup.IsIrreducibleEnd.finrank_eq_natDegree_minpoly`: explicit Krylov basis
  $\{v_0, T v_0, \ldots, T^{d-1} v_0\}$ and dimension equality.
- `PaperLib.SemilinearGroup.orderOf_root_minpoly_eq`,
  `PaperLib.SemilinearGroup.IsIrreducibleEnd.isEmbeddingDegree_natDegree_minpoly`,
  `PaperLib.SemilinearGroup.IsIrreducibleEnd.finrank_eq_embeddingDegree`,
  `PaperLib.SemilinearGroup.IsIrreducibleEnd.isEmbeddingDegree_natCard_natDegree_minpoly`,
  `PaperLib.SemilinearGroup.IsIrreducibleEnd.finrank_eq_embeddingDegree_natCard`: canonical root
  order in `AdjoinRoot (minpoly F T)` and equality of $\dim_F(V)$ and $\deg(\mathrm{minpoly}_F(T))$
  with the multiplicative embedding degree over finite fields.

## References

- R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press (1996),
  doi:10.1017/cbo9780511525926.
- B. Huppert, *Endliche Gruppen I*, Springer (1967), doi:10.1007/978-3-642-64981-3.

## Tags

finite field, embedding degree, multiplicative order, irreducible endomorphism, minimal polynomial,
Krylov basis
-/

public section

section MultiplicativeEmbeddingDegree

namespace PaperLib.FiniteField

/-- A natural number $d$ is the multiplicative embedding degree of $r$ in base $q$ if $q > 0$,
$d > 0$, $r \mid q^d - 1$, and $r \nmid q^m - 1$ for every $1 \le m < d$. -/
def IsEmbeddingDegree (q r d : ℕ) : Prop :=
  0 < q ∧ 0 < d ∧ r ∣ q ^ d - 1 ∧ ∀ m : ℕ, 1 ≤ m → m < d → ¬ (r ∣ q ^ m - 1)

/-- Definitional unfolding of `PaperLib.FiniteField.IsEmbeddingDegree`. -/
lemma isEmbeddingDegree_def (q r d : ℕ) :
    IsEmbeddingDegree q r d =
      (0 < q ∧ 0 < d ∧ r ∣ q ^ d - 1 ∧ ∀ m : ℕ, 1 ≤ m → m < d → ¬ (r ∣ q ^ m - 1)) := by
  rfl

/-- Characterization of `PaperLib.FiniteField.IsEmbeddingDegree`: $q > 0$, $d > 0$,
$r \mid q^d - 1$, and $r \nmid q^m - 1$ for all $1 \le m < d$. -/
lemma isEmbeddingDegree_iff {q r d : ℕ} :
    IsEmbeddingDegree q r d ↔
      0 < q ∧ 0 < d ∧ r ∣ q ^ d - 1 ∧ ∀ m : ℕ, 1 ≤ m → m < d → ¬ (r ∣ q ^ m - 1) :=
  Iff.rfl

/-- Uniqueness of the multiplicative embedding degree for a given base $q$ and modulus $r$. -/
theorem IsEmbeddingDegree.unique {q r d₁ d₂ : ℕ} (h₁ : IsEmbeddingDegree q r d₁)
    (h₂ : IsEmbeddingDegree q r d₂) : d₁ = d₂ := by
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · exact False.elim (h₂.2.2.2 d₁ h₁.2.1 hlt h₁.2.2.1)
  · rfl
  · exact False.elim (h₁.2.2.2 d₂ h₂.2.1 hgt h₂.2.2.1)

/-- Positive non-vacuity witness: $2$ is the multiplicative embedding degree of $3$ in base $2$. -/
theorem isEmbeddingDegree_two_three_two : IsEmbeddingDegree 2 3 2 := by
  rw [isEmbeddingDegree_iff]
  refine ⟨by omega, by omega, by decide, fun m hm1 hm2 ↦ ?_⟩
  obtain rfl : m = 1 := by omega
  decide

/-- Negative non-tautology witness: $1$ is not the multiplicative embedding degree of $3$ in base
$2$. -/
theorem not_isEmbeddingDegree_two_three_one : ¬ IsEmbeddingDegree 2 3 1 := by
  rw [isEmbeddingDegree_iff]
  rintro ⟨_, _, hdvd, _⟩
  exact absurd hdvd (by decide)

/-- For any positive base $q > 0$, the multiplicative embedding degree of $r = 1$ in base $q$ is
$1$. -/
theorem isEmbeddingDegree_one_right {q : ℕ} (hq : 0 < q) : IsEmbeddingDegree q 1 1 :=
  ⟨hq, Nat.one_pos, one_dvd _, fun _ hm1 hlt ↦ by omega⟩

/-- When $0 < q$, $1 < r$, and $\gcd(q, r) = 1$, the multiplicative order of $q$ in
$\mathbb{Z}/r\mathbb{Z}$ is the multiplicative embedding degree of $r$ in base $q$. -/
theorem isEmbeddingDegree_orderOf_zmod {q r : ℕ} (hq : 0 < q) (hr : 1 < r)
    (hcop : Nat.Coprime q r) :
    IsEmbeddingDegree q r (orderOf (q : ZMod r)) := by
  have : NeZero r := ⟨by omega⟩
  have hpos : 0 < orderOf (q : ZMod r) := by
    rw [← ZMod.coe_unitOfCoprime q hcop, orderOf_units]
    exact orderOf_pos _
  refine ⟨hq, hpos, (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hq _).mpr dvd_rfl,
    fun m hm1 hlt hdvd ↦ ?_⟩
  have hdvd_ord := (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hq m).mp hdvd
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hm1 hdvd_ord)

/-- The multiplicative embedding degree $e(r, q)$ of $r$ in base $q$: the least positive integer
$d$ such that $r \mid q^d - 1$ when $q > 0$ and such a $d$ exists, and $0$ otherwise. -/
noncomputable def embeddingDegree (q r : ℕ) : ℕ := by
  classical
  exact if h : 0 < q ∧ ∃ d : ℕ, 0 < d ∧ r ∣ q ^ d - 1 then Nat.find h.2 else 0

/-- Definitional unfolding of `PaperLib.FiniteField.embeddingDegree`. -/
lemma embeddingDegree_def (q r : ℕ) :
    embeddingDegree q r = by
      classical
      exact if h : 0 < q ∧ ∃ d : ℕ, 0 < d ∧ r ∣ q ^ d - 1 then Nat.find h.2 else 0 := by
  rfl

/-- If $d$ satisfies `PaperLib.FiniteField.IsEmbeddingDegree` for $(q, r)$, then
`PaperLib.FiniteField.embeddingDegree` $q\ r = d$. -/
theorem IsEmbeddingDegree.embeddingDegree_eq {q r d : ℕ} (h : IsEmbeddingDegree q r d) :
    embeddingDegree q r = d := by
  classical
  have hex : 0 < q ∧ ∃ k : ℕ, 0 < k ∧ r ∣ q ^ k - 1 := ⟨h.1, d, h.2.1, h.2.2.1⟩
  have hdef : embeddingDegree q r = Nat.find hex.2 := dite_eq_left hex
  have hspec : 0 < Nat.find hex.2 ∧ r ∣ q ^ Nat.find hex.2 - 1 := Nat.find_spec hex.2
  have hle : Nat.find hex.2 ≤ d := Nat.find_min' hex.2 ⟨h.2.1, h.2.2.1⟩
  have hge : d ≤ Nat.find hex.2 := by
    by_contra hlt
    exact h.2.2.2 (Nat.find hex.2) hspec.1 (not_le.mp hlt) hspec.2
  exact hdef.trans (le_antisymm hle hge)

/-- When $q > 0$ and $r \mid q^d - 1$ for some $d > 0$, `PaperLib.FiniteField.embeddingDegree`
$q\ r$ satisfies `PaperLib.FiniteField.IsEmbeddingDegree`. -/
theorem isEmbeddingDegree_embeddingDegree {q r : ℕ} (hq : 0 < q)
    (hex : ∃ d : ℕ, 0 < d ∧ r ∣ q ^ d - 1) :
    IsEmbeddingDegree q r (embeddingDegree q r) := by
  classical
  have hcond : 0 < q ∧ ∃ d : ℕ, 0 < d ∧ r ∣ q ^ d - 1 := ⟨hq, hex⟩
  have hdef : embeddingDegree q r = Nat.find hcond.2 := dite_eq_left hcond
  rw [hdef]
  have hspec := Nat.find_spec hcond.2
  refine ⟨hq, hspec.1, hspec.2, fun m hm1 hlt hdvd ↦ ?_⟩
  exact Nat.find_min hcond.2 hlt ⟨hm1, hdvd⟩

/-- For base $q = 0$, the multiplicative embedding degree `PaperLib.FiniteField.embeddingDegree`
$0\ r$ defaults to $0$. -/
@[simp, grind =] lemma embeddingDegree_zero_left (r : ℕ) :
    embeddingDegree 0 r = 0 := by
  classical
  rw [embeddingDegree_def, dite_eq_right]
  rintro ⟨hq, _⟩
  exact Nat.lt_irrefl 0 hq

/-- For any positive base $q > 0$, `PaperLib.FiniteField.embeddingDegree` $q\ 1 = 1$. -/
@[simp, grind =] lemma embeddingDegree_one_right {q : ℕ} (hq : 0 < q) :
    embeddingDegree q 1 = 1 :=
  (isEmbeddingDegree_one_right hq).embeddingDegree_eq

/-- When $0 < q$, $1 < r$, and $\gcd(q, r) = 1$, `PaperLib.FiniteField.embeddingDegree` $q\ r$
equals the multiplicative order of $q$ in $\mathbb{Z}/r\mathbb{Z}$. -/
theorem embeddingDegree_eq_orderOf_zmod {q r : ℕ} (hq : 0 < q) (hr : 1 < r)
    (hcop : Nat.Coprime q r) :
    embeddingDegree q r = orderOf (q : ZMod r) :=
  (isEmbeddingDegree_orderOf_zmod hq hr hcop).embeddingDegree_eq

end PaperLib.FiniteField

end MultiplicativeEmbeddingDegree

section IrreducibleEndAndMinpolyBasis

namespace PaperLib.SemilinearGroup

open Polynomial

/-- A linear operator $T \in \mathrm{End}_F(V)$ acts irreducibly on $V$ if $V$ has no nontrivial
proper $T$-invariant $F$-subspaces. -/
def IsIrreducibleEnd {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) : Prop :=
  ∀ W : Submodule F V, (∀ v ∈ W, T v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Characterization of `PaperLib.SemilinearGroup.IsIrreducibleEnd`: every $T$-invariant
$F$-subspace of $V$ is either $\bot$ or $\top$. -/
lemma isIrreducibleEnd_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) :
    IsIrreducibleEnd T ↔ ∀ W : Submodule F V, (∀ v ∈ W, T v ∈ W) → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

/-- Characterization of `PaperLib.SemilinearGroup.IsIrreducibleEnd` in terms of the lattice
`Module.End.invtSubmodule` of $T$-invariant submodules. -/
theorem isIrreducibleEnd_iff_invtSubmodule {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) :
    IsIrreducibleEnd T ↔ ∀ W ∈ T.invtSubmodule, W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

/-- Transfer of `PaperLib.SemilinearGroup.IsIrreducibleEnd` along a linear equivalence intertwining
two operators. -/
theorem IsIrreducibleEnd.of_equiv {F V₁ V₂ : Type*} [Field F] [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂] {T₁ : Module.End F V₁} {T₂ : Module.End F V₂}
    (e : V₁ ≃ₗ[F] V₂) (hcomm : ∀ v, e (T₁ v) = T₂ (e v)) (hT₁ : IsIrreducibleEnd T₁) :
    IsIrreducibleEnd T₂ := by
  rw [isIrreducibleEnd_iff]
  intro W₂ hW₂
  have hinv₁ : ∀ v ∈ W₂.comap e.toLinearMap, T₁ v ∈ W₂.comap e.toLinearMap := by
    intro v hv
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, hcomm]
    exact hW₂ (e v) hv
  rcases hT₁ (W₂.comap e.toLinearMap) hinv₁ with hbot | htop
  · left
    rw [eq_bot_iff]
    intro w hw
    have hmem : e.symm w ∈ W₂.comap e.toLinearMap := by
      simpa [Submodule.mem_comap] using hw
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using congrArg e hmem
  · right
    rw [eq_top_iff]
    intro w _
    have hmem : e.symm w ∈ W₂.comap e.toLinearMap := by
      rw [htop]
      trivial
    simpa [Submodule.mem_comap] using hmem

/-- Equivalence invariance of `PaperLib.SemilinearGroup.IsIrreducibleEnd` under intertwining linear
isomorphisms. -/
theorem isIrreducibleEnd_congr {F V₁ V₂ : Type*} [Field F] [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂] {T₁ : Module.End F V₁} {T₂ : Module.End F V₂}
    (e : V₁ ≃ₗ[F] V₂) (hcomm : ∀ v, e (T₁ v) = T₂ (e v)) :
    IsIrreducibleEnd T₁ ↔ IsIrreducibleEnd T₂ :=
  ⟨IsIrreducibleEnd.of_equiv e hcomm,
    IsIrreducibleEnd.of_equiv e.symm fun w ↦ by
      simpa using (congrArg e.symm (hcomm (e.symm w))).symm⟩

/-- Over any field $F$, the identity operator on $F$ acts irreducibly. -/
theorem isIrreducibleEnd_id (F : Type*) [Field F] :
    IsIrreducibleEnd (1 : Module.End F F) := by
  rw [isIrreducibleEnd_iff]
  intro W _
  exact eq_bot_or_eq_top W

/-- Over any field $F$, the identity operator on $F \times F$ does not act irreducibly. -/
theorem not_isIrreducibleEnd_id_prod (F : Type*) [Field F] :
    ¬ IsIrreducibleEnd (1 : Module.End F (F × F)) := by
  intro hirr
  let W : Submodule F (F × F) := LinearMap.fst F F F |>.ker
  rcases hirr W (fun _ hv ↦ hv) with hbot | htop
  · have hmem : ((0 : F), (1 : F)) ∈ W := rfl
    rw [hbot, Submodule.mem_bot, Prod.mk_eq_zero] at hmem
    exact one_ne_zero hmem.2
  · have hmem : ((1 : F), (0 : F)) ∈ W := by rw [htop]; trivial
    exact one_ne_zero hmem

/-- For $T \in \mathrm{End}_F(V)$ and $v_0 \in V$, the polynomial evaluation map
$f \mapsto f(T)(v_0)$. -/
noncomputable def aevalLinearMap {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (v₀ : V) : F[X] →ₗ[F] V where
  toFun f := (aeval T f) v₀
  map_add' f g := by simp
  map_smul' c f := by simp

/-- Definitional unfolding of `PaperLib.SemilinearGroup.aevalLinearMap`. -/
lemma aevalLinearMap_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (v₀ : V) :
    aevalLinearMap T v₀ =
      { toFun := fun f ↦ (aeval T f) v₀
        map_add' := fun f g ↦ by simp
        map_smul' := fun c f ↦ by simp } := by
  rfl

/-- Evaluating `PaperLib.SemilinearGroup.aevalLinearMap` $T\ v_0$ on a polynomial $f \in F[X]$
yields $f(T)(v_0)$. -/
@[simp, grind =] lemma aevalLinearMap_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (v₀ : V) (f : F[X]) :
    aevalLinearMap T v₀ f = (aeval T f) v₀ := by
  rfl

/-- If $T \in \mathrm{End}_F(V)$ acts irreducibly and $v_0 \in V \setminus \{0\}$, then
`PaperLib.SemilinearGroup.aevalLinearMap` $T\ v_0$ is surjective. -/
theorem IsIrreducibleEnd.aevalLinearMap_surjective {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {T : Module.End F V} (hT : IsIrreducibleEnd T) {v₀ : V} (hv₀ : v₀ ≠ 0) :
    Function.Surjective (aevalLinearMap T v₀) := by
  rw [← LinearMap.range_eq_top]
  have hinv : ∀ w ∈ LinearMap.range (aevalLinearMap T v₀),
      T w ∈ LinearMap.range (aevalLinearMap T v₀) := by
    rintro _ ⟨f, rfl⟩
    refine ⟨X * f, ?_⟩
    simp [map_mul]
  rcases hT (LinearMap.range (aevalLinearMap T v₀)) hinv with hbot | htop
  · exfalso
    have hmem : v₀ ∈ LinearMap.range (aevalLinearMap T v₀) := ⟨1, by simp⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv₀ hmem
  · exact htop

/-- If $T \in \mathrm{End}_F(V)$ acts irreducibly and $v_0 \in V \setminus \{0\}$, then
$f(T)(v_0) = 0 \iff f(T) = 0$. -/
theorem IsIrreducibleEnd.aevalLinearMap_eq_zero_iff {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {T : Module.End F V} (hT : IsIrreducibleEnd T) {v₀ : V} (hv₀ : v₀ ≠ 0)
    (f : F[X]) :
    (aeval T f) v₀ = 0 ↔ aeval T f = 0 := by
  refine ⟨fun hf0 ↦ LinearMap.ext fun w ↦ ?_, fun hf ↦ by simp [hf]⟩
  obtain ⟨g, rfl⟩ := hT.aevalLinearMap_surjective hv₀ w
  calc (aeval T f) ((aeval T g) v₀)
      = (aeval T (f * g)) v₀ := by rw [map_mul, mul_apply_eq_comp]
    _ = (aeval T (g * f)) v₀ := by rw [mul_comm]
    _ = (aeval T g) ((aeval T f) v₀) := by rw [map_mul, mul_apply_eq_comp]
    _ = 0 := by rw [hf0, map_zero]

/-- If $T \in \mathrm{End}_F(V)$ acts irreducibly and $v_0 \in V \setminus \{0\}$, the kernel of
`PaperLib.SemilinearGroup.aevalLinearMap` $T\ v_0$ is the scalar restriction to $F$ of the
principal ideal generated by `minpoly F T`. -/
theorem IsIrreducibleEnd.ker_aevalLinearMap_eq_span_minpoly {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {T : Module.End F V} (hT : IsIrreducibleEnd T) {v₀ : V}
    (hv₀ : v₀ ≠ 0) :
    LinearMap.ker (aevalLinearMap T v₀) =
      (Ideal.span {minpoly F T}).restrictScalars F := by
  ext f
  rw [LinearMap.mem_ker, aevalLinearMap_apply, hT.aevalLinearMap_eq_zero_iff hv₀ f,
    Submodule.restrictScalars_mem, Ideal.mem_span_singleton, minpoly.dvd_iff]

/-- Any operator $T \in \mathrm{End}_F(V)$ of positive multiplicative order $r \ge 1$ is integral
over $F$. -/
theorem isIntegral_of_orderOf_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {T : Module.End F V} {r : ℕ} (hr : 1 ≤ r) (hord : orderOf T = r) :
    IsIntegral F T := by
  refine ⟨X ^ r - 1, monic_X_pow_sub_C 1 (by omega), ?_⟩
  rw [← aeval_def, map_sub, map_pow, aeval_X, map_one, ((orderOf_eq_iff hr).mp hord).1, sub_self]

/-- Over a nontrivial vector space $V$, if $T \in \mathrm{End}_F(V)$ is integral over $F$ and acts
irreducibly on $V$, then its minimal polynomial `minpoly F T` is irreducible. -/
theorem IsIrreducibleEnd.irreducible_minpoly {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Nontrivial V] {T : Module.End F V} (hT : IsIrreducibleEnd T) (hInt : IsIntegral F T) :
    Irreducible (minpoly F T) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hne0 : minpoly F T ≠ 0 := minpoly.ne_zero hInt
  refine ⟨fun hu ↦ by
      have hpos := minpoly.natDegree_pos hInt
      have h0 := natDegree_eq_zero_of_isUnit hu
      omega,
    fun f g hfg ↦ ?_⟩
  have hprod : (aeval T f) ((aeval T g) v₀) = 0 := by
    rw [← mul_apply_eq_comp, ← map_mul, ← hfg, minpoly.aeval, LinearMap.zero_apply]
  by_cases hgv : (aeval T g) v₀ = 0
  · left
    have hg0 : aeval T g = 0 := (hT.aevalLinearMap_eq_zero_iff hv₀ g).mp hgv
    obtain ⟨q, hq⟩ := minpoly.dvd F T hg0
    have h1 : minpoly F T * 1 = minpoly F T * (f * q) := by
      calc minpoly F T * 1 = f * g := by rw [mul_one, hfg]
        _ = minpoly F T * (f * q) := by rw [hq]; ring
    exact isUnit_iff_exists_inv.mpr ⟨q, (mul_left_cancel₀ hne0 h1).symm⟩
  · right
    have hf0 : aeval T f = 0 := (hT.aevalLinearMap_eq_zero_iff hgv f).mp hprod
    obtain ⟨q, hq⟩ := minpoly.dvd F T hf0
    have h1 : minpoly F T * 1 = minpoly F T * (q * g) := by
      calc minpoly F T * 1 = f * g := by rw [mul_one, hfg]
        _ = minpoly F T * (q * g) := by rw [hq]; ring
    exact isUnit_iff_exists_inv'.mpr ⟨q, (mul_left_cancel₀ hne0 h1).symm⟩

private lemma aeval_eq_sum_range {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (f : F[X]) {d : ℕ} (hd : f = 0 ∨ f.natDegree < d) (v₀ : V) :
    (aeval T f) v₀ = ∑ i : Fin d, f.coeff i.val • (T ^ i.val) v₀ := by
  have hsum : f = ∑ i ∈ Finset.range d, monomial i (f.coeff i) := by
    rcases hd with rfl | hlt
    · simp
    · exact Polynomial.as_sum_range' f d hlt
  conv_lhs => rw [hsum]
  rw [map_sum, LinearMap.sum_apply, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [aeval_monomial]

/-- Linear independence of the Krylov iterates $\{v_0, T v_0, \ldots, T^{d-1} v_0\}$ of length
$d = \deg(\mathrm{minpoly}_F(T))$ for an integral irreducible operator $T$ and $v_0 \ne 0$. -/
theorem linearIndependent_minpolyBasis {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Nontrivial V] {T : Module.End F V} (hT : IsIrreducibleEnd T) (hInt : IsIntegral F T) {v₀ : V}
    (hv₀ : v₀ ≠ 0) :
    LinearIndependent F (fun i : Fin (minpoly F T).natDegree ↦ (T ^ i.val) v₀) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  let f : F[X] := ∑ j : Fin (minpoly F T).natDegree, monomial j.val (c j)
  have hdeg : f = 0 ∨ f.natDegree < (minpoly F T).natDegree := by
    by_cases hf0 : f = 0
    · exact Or.inl hf0
    · right
      refine (natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨minpoly.natDegree_pos hInt, fun j _ ↦ ?_⟩
      exact (natDegree_monomial_le (c j)).trans_lt j.isLt
  have hcoeff (j : Fin (minpoly F T).natDegree) : f.coeff j.val = c j := by
    simp [f, coeff_monomial, Finsupp.single_apply, ← Fin.ext_iff]
  have haeval : (aeval T f) v₀ = 0 := by
    rw [aeval_eq_sum_range T f hdeg v₀]
    simpa [hcoeff] using hc
  have hdvd : minpoly F T ∣ f :=
    minpoly.dvd F T ((hT.aevalLinearMap_eq_zero_iff hv₀ f).mp haeval)
  have hf0 : f = 0 := by
    by_contra hne
    exact (not_lt_of_ge (natDegree_le_of_dvd hdvd hne)) (hdeg.resolve_left hne)
  rw [← hcoeff i, hf0, coeff_zero]

/-- Spanning property of the Krylov iterates $\{v_0, T v_0, \ldots, T^{d-1} v_0\}$ of length
$d = \deg(\mathrm{minpoly}_F(T))$ for an integral irreducible operator $T$ and $v_0 \ne 0$. -/
theorem top_le_span_minpolyBasis {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Nontrivial V] {T : Module.End F V} (hT : IsIrreducibleEnd T) (hInt : IsIntegral F T) {v₀ : V}
    (hv₀ : v₀ ≠ 0) :
    ⊤ ≤ Submodule.span F (Set.range fun i : Fin (minpoly F T).natDegree ↦ (T ^ i.val) v₀) := by
  intro w _
  obtain ⟨g, rfl⟩ := hT.aevalLinearMap_surjective hv₀ w
  let r := g %ₘ minpoly F T
  have hmon : (minpoly F T).Monic := minpoly.monic hInt
  have hne1 : minpoly F T ≠ 1 := fun h1 ↦ by
    have hpos := minpoly.natDegree_pos hInt
    rw [h1, natDegree_one] at hpos
    omega
  have hr_deg : r = 0 ∨ r.natDegree < (minpoly F T).natDegree :=
    Or.inr (natDegree_modByMonic_lt g hmon hne1)
  have haeval_eq : (aeval T g) v₀ = (aeval T r) v₀ := by
    conv_lhs => rw [← modByMonic_add_div g (minpoly F T)]
    simp [r, minpoly.aeval]
  rw [aevalLinearMap_apply, haeval_eq, aeval_eq_sum_range T r hr_deg v₀]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- If $T \in \mathrm{End}_F(V)$ is integral over $F$ and acts irreducibly on $V$, then for any
nonzero vector $v_0 \in V \setminus \{0\}$, the family $\{v_0, T v_0, \ldots, T^{d-1} v_0\}$ of
size $d = \deg(\mathrm{minpoly}_F(T))$ is an $F$-basis of $V$. -/
noncomputable def minpolyBasis {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Nontrivial V]
    {T : Module.End F V} (hT : IsIrreducibleEnd T) (hInt : IsIntegral F T) {v₀ : V}
    (hv₀ : v₀ ≠ 0) :
    Module.Basis (Fin (minpoly F T).natDegree) F V :=
  Module.Basis.mk (linearIndependent_minpolyBasis hT hInt hv₀)
    (top_le_span_minpolyBasis hT hInt hv₀)

/-- Definitional unfolding of `PaperLib.SemilinearGroup.minpolyBasis`. -/
lemma minpolyBasis_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Nontrivial V]
    {T : Module.End F V} (hT : IsIrreducibleEnd T) (hInt : IsIntegral F T) {v₀ : V}
    (hv₀ : v₀ ≠ 0) :
    minpolyBasis hT hInt hv₀ =
      Module.Basis.mk (linearIndependent_minpolyBasis hT hInt hv₀)
        (top_le_span_minpolyBasis hT hInt hv₀) := by
  rfl

/-- Evaluating `PaperLib.SemilinearGroup.minpolyBasis` at index $i$ yields the Krylov iterate
$T^i v_0$. -/
@[simp, grind =] lemma minpolyBasis_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Nontrivial V] {T : Module.End F V} (hT : IsIrreducibleEnd T) (hInt : IsIntegral F T)
    {v₀ : V} (hv₀ : v₀ ≠ 0) (i : Fin (minpoly F T).natDegree) :
    minpolyBasis hT hInt hv₀ i = (T ^ i.val) v₀ := by
  simp [minpolyBasis]

/-- If $T \in \mathrm{End}_F(V)$ is integral over $F$ and acts irreducibly on a nontrivial vector
space $V$, then $\dim_F(V) = \deg(\mathrm{minpoly}_F(T))$. -/
theorem IsIrreducibleEnd.finrank_eq_natDegree_minpoly {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Nontrivial V] {T : Module.End F V} (hT : IsIrreducibleEnd T)
    (hInt : IsIntegral F T) :
    Module.finrank F V = (minpoly F T).natDegree := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  rw [Module.finrank_eq_card_basis (minpolyBasis hT hInt hv₀), Fintype.card_fin]

private lemma root_minpoly_pow_eq_one_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (k : ℕ) :
    (AdjoinRoot.root (minpoly F T)) ^ k = 1 ↔ T ^ k = 1 := by
  calc (AdjoinRoot.root (minpoly F T)) ^ k = 1
      ↔ (AdjoinRoot.root (minpoly F T)) ^ k - 1 = 0 := sub_eq_zero.symm
    _ ↔ aeval (AdjoinRoot.root (minpoly F T)) (X ^ k - 1 : F[X]) = 0 := by
        rw [map_sub, map_pow, aeval_X, map_one]
    _ ↔ AdjoinRoot.mk (minpoly F T) (X ^ k - 1) = 0 := by rw [AdjoinRoot.aeval_eq]
    _ ↔ minpoly F T ∣ X ^ k - 1 := AdjoinRoot.mk_eq_zero
    _ ↔ aeval T (X ^ k - 1 : F[X]) = 0 :=
        ⟨fun ⟨q, hq⟩ ↦ by simp [hq, minpoly.aeval], minpoly.dvd F T⟩
    _ ↔ T ^ k - 1 = 0 := by rw [map_sub, map_pow, aeval_X, map_one]
    _ ↔ T ^ k = 1 := sub_eq_zero

/-- For any operator $T \in \mathrm{End}_F(V)$ of positive multiplicative order $r \ge 1$, the
canonical root of `minpoly F T` in `AdjoinRoot (minpoly F T)` has multiplicative order $r$. -/
theorem orderOf_root_minpoly_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {T : Module.End F V} {r : ℕ} (hr : 1 ≤ r) (hord : orderOf T = r) :
    orderOf (AdjoinRoot.root (minpoly F T)) = r := by
  obtain ⟨hTr, hlt⟩ := (orderOf_eq_iff hr).mp hord
  refine (orderOf_eq_iff hr).mpr ⟨(root_minpoly_pow_eq_one_iff T r).mpr hTr, fun m hm hpos ↦ ?_⟩
  rw [Ne, root_minpoly_pow_eq_one_iff T m]
  exact hlt m hm hpos

private lemma not_dvd_pow_sub_one_of_lt_natDegree {F : Type*} [Field F] [Fintype F]
    {μ : Polynomial F} (hirr : Irreducible μ) {r m : ℕ} (hroot : (AdjoinRoot.root μ) ^ r = 1)
    (hm1 : 1 ≤ m) (hmd : m < μ.natDegree) :
    ¬ (r ∣ Fintype.card F ^ m - 1) := by
  intro hdvd
  have : Fact (Irreducible μ) := ⟨hirr⟩
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : CharP (AdjoinRoot μ) p := charP_of_injective_algebraMap' F p
  obtain ⟨n, _, hq⟩ := _root_.FiniteField.card F p
  have hqm : Fintype.card F ^ m = p ^ (n.val * m) := by rw [hq, ← pow_mul]
  let φ : AdjoinRoot μ →+* AdjoinRoot μ := frobenius (AdjoinRoot μ) p ^ (n.val * m)
  have hφ_apply (x : AdjoinRoot μ) : φ x = x ^ (Fintype.card F ^ m) := by
    rw [hqm, RingHom.coe_pow]
    exact iterate_frobenius p (n.val * m) x
  have hφ_id : φ = RingHom.id (AdjoinRoot μ) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun c ↦ ?_) ?_
    · simp only [RingHom.comp_apply, RingHom.id_apply, hφ_apply, ← map_pow,
        _root_.FiniteField.pow_card_pow]
    · simp only [RingHom.id_apply, hφ_apply]
      obtain ⟨k, hk⟩ := hdvd
      have h1 : 1 ≤ Fintype.card F ^ m := Nat.one_le_pow m _ Fintype.card_pos
      calc (AdjoinRoot.root μ) ^ (Fintype.card F ^ m)
          = (AdjoinRoot.root μ) ^ (Fintype.card F ^ m - 1 + 1) := by rw [Nat.sub_add_cancel h1]
        _ = ((AdjoinRoot.root μ) ^ r) ^ k * AdjoinRoot.root μ := by rw [pow_succ, hk, pow_mul]
        _ = AdjoinRoot.root μ := by rw [hroot, one_pow, one_mul]
  have : Finite (AdjoinRoot μ) :=
    Finite.of_equiv _ (AdjoinRoot.powerBasis hirr.ne_zero).basis.equivFun.symm.toEquiv
  let _ : Fintype (AdjoinRoot μ) := Fintype.ofFinite (AdjoinRoot μ)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (AdjoinRoot μ)ˣ)
  have hg_pow : g ^ (Fintype.card F ^ m - 1) = 1 := by
    ext
    have hgx : (g : AdjoinRoot μ) ^ (Fintype.card F ^ m) = g := by
      simpa [hφ_apply] using RingHom.congr_fun hφ_id (g : AdjoinRoot μ)
    have h1 : 1 ≤ Fintype.card F ^ m := Nat.one_le_pow m _ Fintype.card_pos
    exact mul_right_cancel₀ g.ne_zero
      (by rw [Units.val_pow_eq_pow_val, ← pow_succ, Nat.sub_add_cancel h1, hgx, Units.val_one,
            one_mul])
  have hord_g : orderOf g = Fintype.card F ^ μ.natDegree - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      Module.card_eq_pow_finrank (K := F), (AdjoinRoot.powerBasis hirr.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
  have hdvd_ord : Fintype.card F ^ μ.natDegree - 1 ∣ Fintype.card F ^ m - 1 :=
    hord_g ▸ orderOf_dvd_iff_pow_eq_one.mpr hg_pow
  have hqm_pos : 0 < Fintype.card F ^ m - 1 := by
    have : 2 ≤ Fintype.card F ^ m := le_trans Fintype.one_lt_card (Nat.le_self_pow (by omega) _)
    omega
  have hle := Nat.le_of_dvd hqm_pos hdvd_ord
  have hlt : Fintype.card F ^ m < Fintype.card F ^ μ.natDegree :=
    (Nat.pow_lt_pow_iff_right Fintype.one_lt_card).mpr hmd
  omega

/-- Over a finite field $F$ of cardinality $q$, if $T \in \mathrm{End}_F(V)$ acts irreducibly on a
nontrivial space $V$ and has multiplicative order $r \ge 1$, then $\deg(\mathrm{minpoly}_F(T))$ is
the multiplicative embedding degree $e(r, q)$. -/
theorem IsIrreducibleEnd.isEmbeddingDegree_natDegree_minpoly {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Nontrivial V] {T : Module.End F V} (hT : IsIrreducibleEnd T)
    {r : ℕ} (hr : 1 ≤ r) (hord : orderOf T = r) :
    FiniteField.IsEmbeddingDegree (Fintype.card F) r (minpoly F T).natDegree := by
  have hInt := isIntegral_of_orderOf_eq hr hord
  have hirr := hT.irreducible_minpoly hInt
  have : Fact (Irreducible (minpoly F T)) := ⟨hirr⟩
  have : Finite (AdjoinRoot (minpoly F T)) :=
    Finite.of_equiv _ (AdjoinRoot.powerBasis hirr.ne_zero).basis.equivFun.symm.toEquiv
  let _ : Fintype (AdjoinRoot (minpoly F T)) := Fintype.ofFinite (AdjoinRoot (minpoly F T))
  have hord_root := orderOf_root_minpoly_eq hr hord
  have hroot_pow : (AdjoinRoot.root (minpoly F T)) ^ r = 1 :=
    hord_root ▸ pow_orderOf_eq_one _
  let u : (AdjoinRoot (minpoly F T))ˣ :=
    Units.ofPowEqOne (AdjoinRoot.root (minpoly F T)) r hroot_pow (by omega)
  have hu_ord : orderOf u = r := by
    rw [← orderOf_units, Units.val_ofPowEqOne, hord_root]
  have hdvd_card : r ∣ Fintype.card F ^ (minpoly F T).natDegree - 1 := by
    rw [← hu_ord, ← AdjoinRoot.powerBasis_dim hirr.ne_zero,
      ← (AdjoinRoot.powerBasis hirr.ne_zero).finrank,
      ← Module.card_eq_pow_finrank (K := F), ← Fintype.card_units]
    exact orderOf_dvd_card
  exact ⟨Fintype.card_pos, minpoly.natDegree_pos hInt, hdvd_card,
    fun m hm1 hmd ↦ not_dvd_pow_sub_one_of_lt_natDegree hirr hroot_pow hm1 hmd⟩

/-- Over a finite field $F$ of cardinality $q$, if $T \in \mathrm{End}_F(V)$ acts irreducibly on a
nontrivial space $V$ and has multiplicative order $r \ge 1$, then both $\dim_F(V)$ and
$\deg(\mathrm{minpoly}_F(T))$ equal `PaperLib.FiniteField.embeddingDegree` $(|F|)\ r$. -/
theorem IsIrreducibleEnd.finrank_eq_embeddingDegree {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Nontrivial V] {T : Module.End F V} (hT : IsIrreducibleEnd T)
    {r : ℕ} (hr : 1 ≤ r) (hord : orderOf T = r) :
    Module.finrank F V = FiniteField.embeddingDegree (Fintype.card F) r ∧
      (minpoly F T).natDegree = FiniteField.embeddingDegree (Fintype.card F) r := by
  have hInt := isIntegral_of_orderOf_eq hr hord
  have hemb := (hT.isEmbeddingDegree_natDegree_minpoly hr hord).embeddingDegree_eq.symm
  exact ⟨(hT.finrank_eq_natDegree_minpoly hInt).trans hemb, hemb⟩

/-- Decidability-free `Nat.card` version of
`PaperLib.SemilinearGroup.IsIrreducibleEnd.isEmbeddingDegree_natDegree_minpoly` over any
`[Finite F]`. -/
theorem IsIrreducibleEnd.isEmbeddingDegree_natCard_natDegree_minpoly {F V : Type*} [Field F]
    [Finite F] [AddCommGroup V] [Module F V] [Nontrivial V] {T : Module.End F V}
    (hT : IsIrreducibleEnd T) {r : ℕ} (hr : 1 ≤ r) (hord : orderOf T = r) :
    FiniteField.IsEmbeddingDegree (Nat.card F) r (minpoly F T).natDegree := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact hT.isEmbeddingDegree_natDegree_minpoly hr hord

/-- Decidability-free `Nat.card` version of
`PaperLib.SemilinearGroup.IsIrreducibleEnd.finrank_eq_embeddingDegree` over any `[Finite F]`. -/
theorem IsIrreducibleEnd.finrank_eq_embeddingDegree_natCard {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Nontrivial V] {T : Module.End F V} (hT : IsIrreducibleEnd T)
    {r : ℕ} (hr : 1 ≤ r) (hord : orderOf T = r) :
    Module.finrank F V = FiniteField.embeddingDegree (Nat.card F) r ∧
      (minpoly F T).natDegree = FiniteField.embeddingDegree (Nat.card F) r := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact hT.finrank_eq_embeddingDegree hr hord

end PaperLib.SemilinearGroup

end IrreducibleEndAndMinpolyBasis
