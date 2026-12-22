module

public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.RingTheory.Artinian.Defs
public import TauCeti.LinearAlgebra.End.RangePow

import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.LinearAlgebra.End.Prod

/-!
# Operator Ascent and Descent, Riesz Decomposition, and Algebraic Weyl–Browder Theory

This module develops operator ascent and descent, Riesz direct-sum decompositions, and algebraic
Fredholm, Weyl, and Browder index theory on `Mathlib.Algebra.Module.LinearMap.Index`,
`TauCeti.LinearAlgebra.End.RangePow`, and `TauCeti.Algebra.Module.LinearMap.Index`:

1. **Operator ascent and descent** (`Module.End.HasAscentAt`, `Module.End.HasFiniteAscent`,
   `Module.End.HasDescentAt`, `Module.End.HasFiniteDescent`, `Module.End.ascent`,
   `Module.End.descent`): stabilization, disjointness, conjugation and product laws, values on $0$
   and $1$, and finiteness on Noetherian and Artinian modules over semirings.
2. **Kaashoek–Taylor equality and Riesz decomposition** (`Module.End.ascent_eq_descent`,
   `Module.End.rieszDecompositionEquiv`): codisjointness, equality of finite ascent and descent,
   and the Riesz equivalence $M \simeq_R \ker(T^p) \times \mathrm{im}(T^p)$ over rings.
3. **Algebraic Fredholm, Weyl, and Browder operators** (`LinearMap.nullity`,
   `LinearMap.deficiency`, `LinearMap.IsFredholmLinearMap`, `LinearMap.IsWeylLinearMap`,
   `LinearMap.IsBrowderLinearMap`): $\mathbb{N}_\infty$ nullity and deficiency, bridges to
   `LinearMap.index`, composition laws, the Browder $\implies$ Weyl $\implies$ Fredholm hierarchy,
   Aiena's index inequalities, and nontrivial shift witnesses.

## Main declarations

- `Module.End.HasAscentAt`, `Module.End.HasFiniteAscent`, `Module.End.HasDescentAt`,
  `Module.End.HasFiniteDescent`, `Module.End.ascent`, `Module.End.descent`,
  `Module.End.ascent_eq_descent`, `Module.End.rieszDecompositionEquiv`
- `LinearMap.nullity`, `LinearMap.deficiency`, `LinearMap.HasFiniteKernel`,
  `LinearMap.HasFiniteCokernel`, `LinearMap.IsFredholmLinearMap`, `LinearMap.IsWeylLinearMap`,
  `LinearMap.IsBrowderLinearMap`
- `Module.End.nilpotentShift`, `Module.End.finsuppRightShift`, `Module.End.finsuppLeftShift`
-/

@[expose] public section

namespace Module.End

private lemma enat_eq_of_forall_le_natCast {a b : ℕ∞} (h : ∀ n : ℕ, a ≤ n ↔ b ≤ n) : a = b := by
  have hle {x y : ℕ∞} (hxy : ∀ n : ℕ, x ≤ n → y ≤ n) : y ≤ x :=
    match x with | ⊤ => le_top | (n : ℕ) => hxy n le_rfl
  exact le_antisymm (hle fun n ↦ (h n).mpr) (hle fun n ↦ (h n).mp)

private lemma enat_lt_top_iff_exists_le {a : ℕ∞} : a < ⊤ ↔ ∃ n : ℕ, a ≤ n :=
  ⟨fun h ↦ let ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h.ne; ⟨n, hn.symm.le⟩,
    fun ⟨n, hn⟩ ↦ hn.trans_lt (ENat.natCast_lt_top n)⟩

private lemma enat_eq_natCast_iff {a : ℕ∞} {P : ℕ → Prop} (h : ∀ n : ℕ, a ≤ n ↔ P n) (p : ℕ) :
    a = p ↔ P p ∧ ∀ m < p, ¬ P m := by
  refine ⟨fun hp ↦ ⟨(h p).mp hp.le, fun m hm hmP ↦ hm.not_ge (Nat.cast_le.mp (hp ▸ (h m).mpr hmP))⟩,
    fun ⟨hp, hmin⟩ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp (((h p).mpr hp).trans_lt (ENat.natCast_lt_top p)).ne
  exact congrArg Nat.cast (le_antisymm (Nat.cast_le.mp ((h p).mpr hp))
    (not_lt.mp (hmin m · ((h m).mp le_rfl))))

private lemma sInf_image_natCast_le_iff {P : ℕ → Prop} (hP : ∀ ⦃a b⦄, a ≤ b → P a → P b) (n : ℕ) :
    sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | P k}) ≤ n ↔ P n := by
  refine ⟨fun hle ↦ ?_, fun hn ↦ sInf_le ⟨n, hn, rfl⟩⟩
  have hne : ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | P k}).Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun h ↦ (ENat.natCast_lt_top n).not_ge (by simp [h] at hle)
  obtain ⟨k, hk, hkeq⟩ := csInf_mem hne
  exact hP (Nat.cast_le.mp (hkeq ▸ hle)) hk

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- An endomorphism $T \in \mathrm{End}_R(M)$ over a semiring $R$ has *ascent at* $p \in \mathbb{N}$
if $\ker(T^p) = \ker(T^{p+1})$. -/
def HasAscentAt (T : Module.End R M) (p : ℕ) : Prop :=
  LinearMap.ker (T ^ p) = LinearMap.ker (T ^ (p + 1))

/-- Definitional expansion of `Module.End.HasAscentAt`. -/
theorem hasAscentAt_def (T : Module.End R M) (p : ℕ) :
    T.HasAscentAt p = (LinearMap.ker (T ^ p) = LinearMap.ker (T ^ (p + 1))) := rfl

@[simp, grind =] theorem hasAscentAt_iff (T : Module.End R M) (p : ℕ) :
    T.HasAscentAt p ↔ LinearMap.ker (T ^ p) = LinearMap.ker (T ^ (p + 1)) := Iff.rfl

/-- An endomorphism $T \in \mathrm{End}_R(M)$ over a semiring $R$ has *finite ascent* if there
exists $p \in \mathbb{N}$ such that $\ker(T^p) = \ker(T^{p+1})$. -/
def HasFiniteAscent (T : Module.End R M) : Prop := ∃ p : ℕ, T.HasAscentAt p

/-- Definitional expansion of `Module.End.HasFiniteAscent`. -/
theorem hasFiniteAscent_def (T : Module.End R M) :
    T.HasFiniteAscent = ∃ p : ℕ, T.HasAscentAt p := rfl

@[simp, grind =] theorem hasFiniteAscent_iff (T : Module.End R M) :
    T.HasFiniteAscent ↔ ∃ p : ℕ, LinearMap.ker (T ^ p) = LinearMap.ker (T ^ (p + 1)) := Iff.rfl

/-- An endomorphism $T \in \mathrm{End}_R(M)$ over a semiring $R$ has *descent at*
$q \in \mathbb{N}$ if $\mathrm{im}(T^q) = \mathrm{im}(T^{q+1})$. -/
def HasDescentAt (T : Module.End R M) (q : ℕ) : Prop :=
  LinearMap.range (T ^ q) = LinearMap.range (T ^ (q + 1))

/-- Definitional expansion of `Module.End.HasDescentAt`. -/
theorem hasDescentAt_def (T : Module.End R M) (q : ℕ) :
    T.HasDescentAt q = (LinearMap.range (T ^ q) = LinearMap.range (T ^ (q + 1))) := rfl

@[simp, grind =] theorem hasDescentAt_iff (T : Module.End R M) (q : ℕ) :
    T.HasDescentAt q ↔ LinearMap.range (T ^ q) = LinearMap.range (T ^ (q + 1)) := Iff.rfl

/-- An endomorphism $T \in \mathrm{End}_R(M)$ over a semiring $R$ has *finite descent* if there
exists $q \in \mathbb{N}$ such that $\mathrm{im}(T^q) = \mathrm{im}(T^{q+1})$. -/
def HasFiniteDescent (T : Module.End R M) : Prop := ∃ q : ℕ, T.HasDescentAt q

/-- Definitional expansion of `Module.End.HasFiniteDescent`. -/
theorem hasFiniteDescent_def (T : Module.End R M) :
    T.HasFiniteDescent = ∃ q : ℕ, T.HasDescentAt q := rfl

@[simp, grind =] theorem hasFiniteDescent_iff (T : Module.End R M) :
    T.HasFiniteDescent ↔ ∃ q : ℕ, LinearMap.range (T ^ q) = LinearMap.range (T ^ (q + 1)) := Iff.rfl

/-- The *ascent* $\mathrm{asc}(T) \in \mathbb{N}_\infty$ of $T \in \mathrm{End}_R(M)$ over a
semiring $R$ is the infimum of all $p \in \mathbb{N}$ with $\ker(T^p) = \ker(T^{p+1})$. -/
noncomputable def ascent (T : Module.End R M) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {p : ℕ | T.HasAscentAt p})

/-- Definitional expansion of `Module.End.ascent`. -/
theorem ascent_def (T : Module.End R M) :
    T.ascent = sInf ((Nat.cast : ℕ → ℕ∞) '' {p : ℕ | T.HasAscentAt p}) := rfl

/-- The *descent* $\mathrm{dsc}(T) \in \mathbb{N}_\infty$ of $T \in \mathrm{End}_R(M)$ over a
semiring $R$ is the infimum of $q \in \mathbb{N}$ with $\mathrm{im}(T^q) = \mathrm{im}(T^{q+1})$. -/
noncomputable def descent (T : Module.End R M) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {q : ℕ | T.HasDescentAt q})

/-- Definitional expansion of `Module.End.descent`. -/
theorem descent_def (T : Module.End R M) :
    T.descent = sInf ((Nat.cast : ℕ → ℕ∞) '' {q : ℕ | T.HasDescentAt q}) := rfl

/-- If $T$ has ascent at $p$, then $\ker(T^k) = \ker(T^p)$ for every $k \ge p$. -/
theorem HasAscentAt.ker_pow_eq_of_le {T : Module.End R M} {p k : ℕ}
    (h : T.HasAscentAt p) (hpk : p ≤ k) : LinearMap.ker (T ^ k) = LinearMap.ker (T ^ p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hpk
  clear hpk
  induction m with
  | zero => rw [Nat.add_zero]
  | succ m ih =>
    refine le_antisymm (fun x hx ↦ ?_) (T.iterateKer.monotone (Nat.le_add_right p (m + 1)))
    rw [LinearMap.mem_ker, ← Nat.add_assoc, pow_succ, _root_.mul_apply_eq_comp] at hx
    have hTx : T x ∈ LinearMap.ker (T ^ p) := ih ▸ hx
    have hx' : x ∈ LinearMap.ker (T ^ (p + 1)) := by
      rw [LinearMap.mem_ker, pow_succ, _root_.mul_apply_eq_comp]
      exact hTx
    rwa [← h] at hx'

/-- Upward monotonicity of kernel stabilization for all $k \ge p$. -/
theorem HasAscentAt.mono {T : Module.End R M} {p k : ℕ} (h : T.HasAscentAt p) (hpk : p ≤ k) :
    T.HasAscentAt k :=
  (h.ker_pow_eq_of_le hpk).trans (h.ker_pow_eq_of_le (Nat.le_succ_of_le hpk)).symm

/-- If $T$ has descent at $q$, then $\mathrm{im}(T^k) = \mathrm{im}(T^q)$ for every $k \ge q$. -/
theorem HasDescentAt.range_pow_eq_of_le {T : Module.End R M} {q k : ℕ}
    (h : T.HasDescentAt q) (hqk : q ≤ k) : LinearMap.range (T ^ k) = LinearMap.range (T ^ q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hqk
  exact LinearMap.range_pow_add_eq_of_range_pow_succ_eq h.symm m

/-- Upward monotonicity of range stabilization for all $k \ge q$. -/
theorem HasDescentAt.mono {T : Module.End R M} {q k : ℕ} (h : T.HasDescentAt q) (hqk : q ≤ k) :
    T.HasDescentAt k :=
  (h.range_pow_eq_of_le hqk).trans (h.range_pow_eq_of_le (Nat.le_succ_of_le hqk)).symm

/-- If $T$ has ascent at $p$, then $\ker(T^m)$ and $\mathrm{im}(T^p)$ are disjoint for every
$m \in \mathbb{N}$. -/
theorem HasAscentAt.disjoint_ker_pow_range_pow {T : Module.End R M} {p : ℕ}
    (h : T.HasAscentAt p) (m : ℕ) : Disjoint (LinearMap.ker (T ^ m)) (LinearMap.range (T ^ p)) := by
  rw [Submodule.disjoint_def]; rintro y hy ⟨x, rfl⟩
  have hx : x ∈ LinearMap.ker (T ^ (p + m)) := by
    rw [LinearMap.mem_ker, add_comm, pow_add, _root_.mul_apply_eq_comp]; exact hy
  rwa [h.ker_pow_eq_of_le (Nat.le_add_right p m)] at hx

@[simp, grind =] theorem ascent_le_natCast_iff (T : Module.End R M) (p : ℕ) :
    T.ascent ≤ p ↔ T.HasAscentAt p := sInf_image_natCast_le_iff (fun _ _ hle h ↦ h.mono hle) p

@[simp, grind =] theorem descent_le_natCast_iff (T : Module.End R M) (q : ℕ) :
    T.descent ≤ q ↔ T.HasDescentAt q := sInf_image_natCast_le_iff (fun _ _ hle h ↦ h.mono hle) q

/-- The ascent $\mathrm{asc}(T)$ is finite if and only if $T$ has finite ascent. -/
theorem ascent_lt_top_iff (T : Module.End R M) : T.ascent < ⊤ ↔ T.HasFiniteAscent :=
  enat_lt_top_iff_exists_le.trans (exists_congr (ascent_le_natCast_iff T))

/-- The descent $\mathrm{dsc}(T)$ is finite if and only if $T$ has finite descent. -/
theorem descent_lt_top_iff (T : Module.End R M) : T.descent < ⊤ ↔ T.HasFiniteDescent :=
  enat_lt_top_iff_exists_le.trans (exists_congr (descent_le_natCast_iff T))

@[simp, grind =] theorem ascent_eq_top_iff (T : Module.End R M) :
    T.ascent = ⊤ ↔ ¬ T.HasFiniteAscent := by rw [← ascent_lt_top_iff, lt_top_iff_ne_top, not_not]

@[simp, grind =] theorem descent_eq_top_iff (T : Module.End R M) :
    T.descent = ⊤ ↔ ¬ T.HasFiniteDescent := by rw [← descent_lt_top_iff, lt_top_iff_ne_top, not_not]

/-- Minimality characterization: $\mathrm{asc}(T) = p$ for $p \in \mathbb{N}$ if and only if $T$
has ascent at $p$ and not at any $m < p$. -/
theorem ascent_eq_natCast_iff (T : Module.End R M) (p : ℕ) :
    T.ascent = p ↔ T.HasAscentAt p ∧ ∀ m < p, ¬ T.HasAscentAt m :=
  enat_eq_natCast_iff (ascent_le_natCast_iff T) p

/-- Minimality characterization: $\mathrm{dsc}(T) = q$ for $q \in \mathbb{N}$ if and only if $T$
has descent at $q$ and not at any $m < q$. -/
theorem descent_eq_natCast_iff (T : Module.End R M) (q : ℕ) :
    T.descent = q ↔ T.HasDescentAt q ∧ ∀ m < q, ¬ T.HasDescentAt m :=
  enat_eq_natCast_iff (descent_le_natCast_iff T) q

@[simp, grind =] theorem ascent_eq_zero_iff (T : Module.End R M) :
    T.ascent = 0 ↔ LinearMap.ker T = ⊥ := by
  simpa [one_eq_id, eq_comm] using ascent_le_natCast_iff T 0

@[simp, grind =] theorem descent_eq_zero_iff (T : Module.End R M) :
    T.descent = 0 ↔ LinearMap.range T = ⊤ := by
  simpa [one_eq_id, eq_comm] using descent_le_natCast_iff T 0

/-- The unit endomorphism $1 \in \mathrm{End}_R(M)$ has ascent $0$. -/
@[simp, grind =] theorem ascent_one : ascent (1 : Module.End R M) = 0 :=
  (ascent_eq_zero_iff _).mpr LinearMap.ker_id

/-- The unit endomorphism $1 \in \mathrm{End}_R(M)$ has descent $0$. -/
@[simp, grind =] theorem descent_one : descent (1 : Module.End R M) = 0 :=
  (descent_eq_zero_iff _).mpr LinearMap.range_id

@[simp, grind =] theorem ascent_zero_of_subsingleton [Subsingleton M] :
    ascent (0 : Module.End R M) = 0 := (ascent_eq_zero_iff _).mpr (Subsingleton.elim _ _)

@[simp, grind =] theorem descent_zero_of_subsingleton [Subsingleton M] :
    descent (0 : Module.End R M) = 0 := (descent_eq_zero_iff _).mpr (Subsingleton.elim _ _)

/-- On a nontrivial module over a semiring, the zero endomorphism has ascent $1$. -/
@[simp, grind =] theorem ascent_zero [Nontrivial M] : ascent (0 : Module.End R M) = 1 := by
  refine (ascent_eq_natCast_iff (0 : Module.End R M) 1).mpr ⟨by simp [pow_succ], fun m hm ↦ ?_⟩
  obtain rfl := Nat.lt_one_iff.mp hm; simp

/-- On a nontrivial module over a semiring, the zero endomorphism has descent $1$. -/
@[simp, grind =] theorem descent_zero [Nontrivial M] : descent (0 : Module.End R M) = 1 := by
  refine (descent_eq_natCast_iff (0 : Module.End R M) 1).mpr ⟨by simp [pow_succ], fun m hm ↦ ?_⟩
  obtain rfl := Nat.lt_one_iff.mp hm; simp [one_eq_id]

private lemma submodule_prod_eq_iff {P₁ P₂ : Submodule R M} {Q₁ Q₂ : Submodule R N} :
    P₁.prod Q₁ = P₂.prod Q₂ ↔ P₁ = P₂ ∧ Q₁ = Q₂ := by
  refine ⟨fun h ↦ ⟨Submodule.ext fun x ↦ ?_, Submodule.ext fun y ↦ ?_⟩, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  · simpa [Q₁.zero_mem, Q₂.zero_mem] using Submodule.ext_iff.mp h (x, 0)
  · simpa [P₁.zero_mem, P₂.zero_mem] using Submodule.ext_iff.mp h (0, y)

/-- The ascent of $S \times T$ equals $\max(\mathrm{asc}(S), \mathrm{asc}(T))$. -/
@[simp, grind =] theorem ascent_prodMap (S : Module.End R M) (T : Module.End R N) :
    ascent (S.prodMap T) = max S.ascent T.ascent :=
  enat_eq_of_forall_le_natCast fun n ↦ by
    simp only [ascent_le_natCast_iff, max_le_iff, hasAscentAt_iff, Module.End.prodMap_pow,
      LinearMap.ker_prodMap, submodule_prod_eq_iff]

/-- The descent of $S \times T$ equals $\max(\mathrm{dsc}(S), \mathrm{dsc}(T))$. -/
@[simp, grind =] theorem descent_prodMap (S : Module.End R M) (T : Module.End R N) :
    descent (S.prodMap T) = max S.descent T.descent :=
  enat_eq_of_forall_le_natCast fun n ↦ by
    simp only [descent_le_natCast_iff, max_le_iff, hasDescentAt_iff, Module.End.prodMap_pow,
      LinearMap.range_prodMap, submodule_prod_eq_iff]

private lemma commute_pow_apply {S T : Module.End R M} (hST : Commute S T) (a b : ℕ) (z : M) :
    (S ^ a) ((T ^ b) z) = (T ^ b) ((S ^ a) z) := by
  simpa [_root_.mul_apply_eq_comp] using LinearMap.congr_fun ((hST.pow_pow a b).eq) z

/-- If $S$ and $T$ commute, $S$ has ascent at $p$, and $T$ has ascent at $q$, then $S T$ has
ascent at $\max(p, q)$. -/
theorem hasAscentAt_mul_of_commute {S T : Module.End R M} (hST : Commute S T) {p q : ℕ}
    (hS : S.HasAscentAt p) (hT : T.HasAscentAt q) : (S * T).HasAscentAt (max p q) := by
  set n := max p q
  refine le_antisymm ((S * T).iterateKer.monotone (Nat.le_succ n)) fun x hx ↦ ?_
  rw [LinearMap.mem_ker, hST.mul_pow, _root_.mul_apply_eq_comp] at hx ⊢
  rw [commute_pow_apply hST, pow_succ' T, _root_.mul_apply_eq_comp] at hx
  have hzero : (T ^ n) ((S ^ (n + 1)) x) = 0 :=
    Submodule.disjoint_def.mp ((hT.mono (le_max_right p q)).disjoint_ker_pow_range_pow 1) _
      (by simpa [pow_one] using hx) ⟨(S ^ (n + 1)) x, rfl⟩
  exact LinearMap.mem_ker.mp ((hS.mono (le_max_left p q)).symm ▸
    LinearMap.mem_ker.mpr ((commute_pow_apply hST _ _ x).trans hzero))

/-- If $S$ and $T$ commute, $S$ has descent at $p$, and $T$ has descent at $q$, then $S T$ has
descent at $\max(p, q)$. -/
theorem hasDescentAt_mul_of_commute {S T : Module.End R M} (hST : Commute S T) {p q : ℕ}
    (hS : S.HasDescentAt p) (hT : T.HasDescentAt q) : (S * T).HasDescentAt (max p q) := by
  set n := max p q
  refine le_antisymm ?_ ((S * T).iterateRange.monotone (Nat.le_succ n))
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ : (T ^ n) x ∈ LinearMap.range (T ^ (n + 1)) :=
    (hT.mono (le_max_right p q)) ▸ ⟨x, rfl⟩
  obtain ⟨z, hz⟩ : (S ^ n) y ∈ LinearMap.range (S ^ (n + 1)) :=
    (hS.mono (le_max_left p q)) ▸ ⟨y, rfl⟩
  exact ⟨z, by rw [hST.mul_pow, _root_.mul_apply_eq_comp, commute_pow_apply hST, hz,
    ← commute_pow_apply hST, hy, ← _root_.mul_apply_eq_comp, ← hST.mul_pow]⟩

private lemma conjRingEquiv_apply_apply (e : M ≃ₗ[R] N) (S : Module.End R M) (y : N) :
    (e.conjRingEquiv S) y = e (S (e.symm y)) := rfl

private lemma mem_range_conjRingEquiv (e : M ≃ₗ[R] N) (S : Module.End R M) (y : N) :
    y ∈ LinearMap.range (e.conjRingEquiv S) ↔ e.symm y ∈ LinearMap.range S :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨e.symm x, (e.symm_apply_eq.mpr hx.symm).symm⟩,
    fun ⟨z, hz⟩ ↦ ⟨e z, by simpa [conjRingEquiv_apply_apply] using congrArg e hz⟩⟩

/-- Conjugation via `LinearEquiv.conjRingEquiv` preserves operator ascent. -/
@[simp, grind =] theorem ascent_conjRingEquiv (e : M ≃ₗ[R] N) (T : Module.End R M) :
    ascent (e.conjRingEquiv T) = T.ascent :=
  enat_eq_of_forall_le_natCast fun p ↦ by
    simp only [ascent_le_natCast_iff, hasAscentAt_iff, ← map_pow e.conjRingEquiv, Submodule.ext_iff,
      LinearMap.mem_ker, conjRingEquiv_apply_apply, LinearEquiv.map_eq_zero_iff]
    exact ⟨fun h x ↦ by simpa using h (e x), fun h y ↦ h (e.symm y)⟩

/-- Conjugation via `LinearEquiv.conjRingEquiv` preserves operator descent. -/
@[simp, grind =] theorem descent_conjRingEquiv (e : M ≃ₗ[R] N) (T : Module.End R M) :
    descent (e.conjRingEquiv T) = T.descent :=
  enat_eq_of_forall_le_natCast fun q ↦ by
    simp only [descent_le_natCast_iff, hasDescentAt_iff, ← map_pow e.conjRingEquiv,
      Submodule.ext_iff, mem_range_conjRingEquiv]
    exact ⟨fun h x ↦ by simpa using h (e x), fun h y ↦ h (e.symm y)⟩

/-- Every endomorphism of a Noetherian module over a semiring has finite ascent. -/
theorem hasFiniteAscent_of_isNoetherian [IsNoetherian R M] (T : Module.End R M) :
    T.HasFiniteAscent :=
  (WellFoundedGT.monotone_chain_condition T.iterateKer).imp fun p hp ↦ hp (p + 1) (Nat.le_succ p)

/-- Every endomorphism of an Artinian module over a semiring has finite descent. -/
theorem hasFiniteDescent_of_isArtinian [IsArtinian R M] (T : Module.End R M) :
    T.HasFiniteDescent :=
  (WellFoundedLT.antitone_chain_condition
    (show Antitone (fun n : ℕ ↦ LinearMap.range (T ^ n)) from T.iterateRange.monotone)).imp
    fun q hq ↦ hq (q + 1) (Nat.le_succ q)

end Semiring

section CommSemiring
variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Linear conjugation `LinearEquiv.conj` preserves operator ascent. -/
@[simp, grind =] theorem ascent_conj (e : M ≃ₗ[R] N) (T : Module.End R M) :
    ascent (e.conj T) = T.ascent := ascent_conjRingEquiv e T

/-- Linear conjugation `LinearEquiv.conj` preserves operator descent. -/
@[simp, grind =] theorem descent_conj (e : M ≃ₗ[R] N) (T : Module.End R M) :
    descent (e.conj T) = T.descent := descent_conjRingEquiv e T
end CommSemiring

section SemiringAddCommGroup
variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- If $T \in \mathrm{End}_R(M)$ on an additive-group module has descent at $q$, then $\ker(T^q)$
and $\mathrm{im}(T^m)$ are codisjoint for every $m \in \mathbb{N}$. -/
theorem HasDescentAt.codisjoint_ker_pow_range_pow {T : Module.End R M} {q : ℕ}
    (h : T.HasDescentAt q) (m : ℕ) : Codisjoint (LinearMap.ker (T ^ q)) (LinearMap.range (T ^ m)) :=
  Submodule.codisjoint_iff_exists_add_eq.mpr fun x ↦ by
    obtain ⟨z, hz⟩ : (T ^ q) x ∈ LinearMap.range (T ^ (q + m)) :=
      (h.range_pow_eq_of_le (Nat.le_add_right q m)).symm ▸ ⟨x, rfl⟩
    refine ⟨x - (T ^ m) z, (T ^ m) z, ?_, ⟨z, rfl⟩, sub_add_cancel x _⟩
    rw [LinearMap.mem_ker, map_sub, ← _root_.mul_apply_eq_comp, ← pow_add, hz, sub_self]

/-- Riesz complementarity: if $T$ has both ascent and descent at $p$, then $\ker(T^p)$ and
$\mathrm{im}(T^p)$ are complementary in $M$. -/
theorem isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt {T : Module.End R M} {p : ℕ}
    (ha : T.HasAscentAt p) (hd : T.HasDescentAt p) :
    IsCompl (LinearMap.ker (T ^ p)) (LinearMap.range (T ^ p)) :=
  ⟨ha.disjoint_ker_pow_range_pow p, hd.codisjoint_ker_pow_range_pow p⟩

end SemiringAddCommGroup

section Ring
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Kaashoek–Taylor theorem: if $T \in \mathrm{End}_R(M)$ over a ring $R$ has both finite ascent
and finite descent, then $\mathrm{asc}(T) = \mathrm{dsc}(T)$. -/
theorem ascent_eq_descent {T : Module.End R M}
    (ha : T.HasFiniteAscent) (hd : T.HasFiniteDescent) : T.ascent = T.descent := by
  rcases ha with ⟨p₀, hp₀⟩; rcases hd with ⟨q₀, hq₀⟩
  have hset : {p : ℕ | T.HasAscentAt p} = {q : ℕ | T.HasDescentAt q} := by
    ext n; refine ⟨fun hp ↦ le_antisymm (fun y hy ↦ ?_) (T.iterateRange.monotone (Nat.le_succ n)),
      fun hq ↦ le_antisymm (T.iterateKer.monotone (Nat.le_succ n)) fun x hx ↦ ?_⟩
    · rcases Submodule.mem_sup.mp ((hq₀.codisjoint_ker_pow_range_pow (n + 1)).eq_top ▸
          Submodule.mem_top : y ∈ _) with ⟨u, hu, v, hv, rfl⟩
      have hup := add_sub_cancel_right u v ▸
        (LinearMap.range (T ^ n)).sub_mem hy (T.iterateRange.monotone (Nat.le_succ n) hv)
      rwa [Submodule.disjoint_def.mp (hp.disjoint_ker_pow_range_pow q₀) u hu hup, zero_add]
    · rcases Submodule.mem_sup.mp ((hq.codisjoint_ker_pow_range_pow p₀).eq_top ▸
          Submodule.mem_top : x ∈ _) with ⟨u, hu, v, hv, rfl⟩
      have hvq := add_sub_cancel_left u v ▸
        (LinearMap.ker (T ^ (n + 1))).sub_mem hx (T.iterateKer.monotone (Nat.le_succ n) hu)
      rwa [Submodule.disjoint_def.mp (hp₀.disjoint_ker_pow_range_pow (n + 1)) v hvq hv, add_zero]
  rw [ascent_def, descent_def, hset]

/-- Riesz direct-sum decomposition $M \simeq_R \ker(T^p) \times \mathrm{im}(T^p)$ when
$T \in \mathrm{End}_R(M)$ over a ring $R$ has both ascent and descent at $p$. -/
noncomputable def rieszDecompositionEquiv {T : Module.End R M} {p : ℕ}
    (ha : T.HasAscentAt p) (hd : T.HasDescentAt p) :
    M ≃ₗ[R] LinearMap.ker (T ^ p) × LinearMap.range (T ^ p) :=
  ((LinearMap.ker (T ^ p)).prodEquivOfIsCompl (LinearMap.range (T ^ p))
    (isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt ha hd)).symm

/-- Definitional expansion of `Module.End.rieszDecompositionEquiv`. -/
theorem rieszDecompositionEquiv_def {T : Module.End R M} {p : ℕ}
    (ha : T.HasAscentAt p) (hd : T.HasDescentAt p) :
    rieszDecompositionEquiv ha hd =
      ((LinearMap.ker (T ^ p)).prodEquivOfIsCompl (LinearMap.range (T ^ p))
        (isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt ha hd)).symm := rfl

@[simp, grind =] theorem rieszDecompositionEquiv_apply {T : Module.End R M} {p : ℕ}
    (ha : T.HasAscentAt p) (hd : T.HasDescentAt p) (x : M) :
    rieszDecompositionEquiv ha hd x =
      ((LinearMap.ker (T ^ p)).projectionOnto (LinearMap.range (T ^ p))
          (isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt ha hd) x,
        (LinearMap.range (T ^ p)).projectionOnto (LinearMap.ker (T ^ p))
          (isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt ha hd).symm x) :=
  Submodule.prodEquivOfIsCompl_symm_apply _ x

@[simp, grind =] theorem rieszDecompositionEquiv_symm_apply {T : Module.End R M} {p : ℕ}
    (ha : T.HasAscentAt p) (hd : T.HasDescentAt p)
    (uv : LinearMap.ker (T ^ p) × LinearMap.range (T ^ p)) :
    (rieszDecompositionEquiv ha hd).symm uv = (uv.1 : M) + (uv.2 : M) := rfl

/-- Evaluating `Module.End.rieszDecompositionEquiv` on $u + v$ with $u \in \ker(T^p)$ and
$v \in \mathrm{im}(T^p)$ recovers $(u, v)$. -/
theorem rieszDecompositionEquiv_of_mem {T : Module.End R M} {p : ℕ}
    (ha : T.HasAscentAt p) (hd : T.HasDescentAt p) {u v : M}
    (hu : u ∈ LinearMap.ker (T ^ p)) (hv : v ∈ LinearMap.range (T ^ p)) :
    rieszDecompositionEquiv ha hd (u + v) = (⟨u, hu⟩, ⟨v, hv⟩) :=
  (rieszDecompositionEquiv ha hd).toEquiv.eq_symm_apply.mp rfl

/-- Under finite ascent and finite descent over a ring, injectivity and surjectivity of $T$ are
equivalent. -/
theorem injective_iff_surjective_of_hasFiniteAscent_of_hasFiniteDescent {T : Module.End R M}
    (ha : T.HasFiniteAscent) (hd : T.HasFiniteDescent) :
    Function.Injective T ↔ Function.Surjective T :=
  ⟨fun hinj ↦ let ⟨q, hq⟩ := hd; LinearMap.range_eq_top.mp (by
      simpa [LinearMap.ker_eq_bot.mpr (iterate_injective hinj q)] using
        (hq.codisjoint_ker_pow_range_pow 1).eq_top),
    fun hsurj ↦ let ⟨p, hp⟩ := ha; LinearMap.ker_eq_bot.mp (by
      simpa [LinearMap.range_eq_top.mpr (iterate_surjective hsurj p)] using
        (hp.disjoint_ker_pow_range_pow 1).eq_bot)⟩

private lemma neg_pow_eq_or (T : Module.End R M) (n : ℕ) : (-T) ^ n = T ^ n ∨ (-T) ^ n = -T ^ n :=
  by rw [neg_pow]; rcases neg_one_pow_eq_or (Module.End R M) n with h | h <;> simp [h]

/-- Negating an endomorphism over a ring preserves its ascent. -/
@[simp, grind =] theorem ascent_neg (T : Module.End R M) : ascent (-T) = T.ascent := by
  have h (n : ℕ) : LinearMap.ker ((-T) ^ n) = LinearMap.ker (T ^ n) := by
    rcases neg_pow_eq_or T n with h | h <;> simp [h]
  simp only [ascent_def, hasAscentAt_iff, h]

/-- Negating an endomorphism over a ring preserves its descent. -/
@[simp, grind =] theorem descent_neg (T : Module.End R M) : descent (-T) = T.descent := by
  have h (n : ℕ) : LinearMap.range ((-T) ^ n) = LinearMap.range (T ^ n) := by
    rcases neg_pow_eq_or T n with h | h <;> simp [h]
  simp only [descent_def, hasDescentAt_iff, h]

end Ring

end Module.End

namespace LinearMap

open Module.End

section DivisionRing
variable {R M N P Q : Type*} [DivisionRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- The *nullity* $\alpha(f) = \dim_R(\ker f) \in \mathbb{N}_\infty$ of $f : M \to_R N$ over a
division ring $R$. -/
noncomputable def nullity (f : M →ₗ[R] N) : ℕ∞ := Cardinal.toENat (Module.rank R f.ker)

/-- Definitional expansion of `LinearMap.nullity`. -/
theorem nullity_def (f : M →ₗ[R] N) : f.nullity = Cardinal.toENat (Module.rank R f.ker) := rfl

/-- The *deficiency* $\beta(f) = \dim_R(N / \mathrm{im}\,f) \in \mathbb{N}_\infty$ of
$f : M \to_R N$ over a division ring $R$. -/
noncomputable def deficiency (f : M →ₗ[R] N) : ℕ∞ := Cardinal.toENat (Module.rank R (N ⧸ f.range))

/-- Definitional expansion of `LinearMap.deficiency`. -/
theorem deficiency_def (f : M →ₗ[R] N) :
    f.deficiency = Cardinal.toENat (Module.rank R (N ⧸ f.range)) := rfl

/-- A linear map $f : M \to_R N$ over a division ring $R$ has *finite kernel* if $\ker f$ is
finite-dimensional over $R$. -/
def HasFiniteKernel (f : M →ₗ[R] N) : Prop := Module.Finite R f.ker

/-- Definitional expansion of `LinearMap.HasFiniteKernel`. -/
theorem hasFiniteKernel_def (f : M →ₗ[R] N) : f.HasFiniteKernel = Module.Finite R f.ker := rfl

@[simp, grind =] theorem hasFiniteKernel_iff (f : M →ₗ[R] N) :
    f.HasFiniteKernel ↔ Module.Finite R f.ker := Iff.rfl

/-- A linear map $f : M \to_R N$ over a division ring $R$ has *finite cokernel* if
$N / \mathrm{im}\,f$ is finite-dimensional over $R$. -/
def HasFiniteCokernel (f : M →ₗ[R] N) : Prop := Module.Finite R (N ⧸ f.range)

/-- Definitional expansion of `LinearMap.HasFiniteCokernel`. -/
theorem hasFiniteCokernel_def (f : M →ₗ[R] N) :
    f.HasFiniteCokernel = Module.Finite R (N ⧸ f.range) := rfl

@[simp, grind =] theorem hasFiniteCokernel_iff (f : M →ₗ[R] N) :
    f.HasFiniteCokernel ↔ Module.Finite R (N ⧸ f.range) := Iff.rfl

/-- A linear map $f : M \to_R N$ over a division ring $R$ is *algebraically Fredholm* if both its
kernel and cokernel are finite-dimensional. -/
def IsFredholmLinearMap (f : M →ₗ[R] N) : Prop := f.HasFiniteKernel ∧ f.HasFiniteCokernel

/-- Definitional expansion of `LinearMap.IsFredholmLinearMap`. -/
theorem isFredholmLinearMap_def (f : M →ₗ[R] N) :
    f.IsFredholmLinearMap = (f.HasFiniteKernel ∧ f.HasFiniteCokernel) := rfl

@[simp, grind =] theorem isFredholmLinearMap_iff (f : M →ₗ[R] N) :
    f.IsFredholmLinearMap ↔ f.HasFiniteKernel ∧ f.HasFiniteCokernel := Iff.rfl

/-- A linear map $f : M \to_R N$ over a division ring $R$ is an *algebraic Weyl linear map* if it
is algebraically Fredholm and `f.index = 0`. -/
def IsWeylLinearMap (f : M →ₗ[R] N) : Prop := f.IsFredholmLinearMap ∧ f.index = 0

/-- Definitional expansion of `LinearMap.IsWeylLinearMap`. -/
theorem isWeylLinearMap_def (f : M →ₗ[R] N) :
    f.IsWeylLinearMap = (f.IsFredholmLinearMap ∧ f.index = 0) := rfl

@[simp, grind =] theorem isWeylLinearMap_iff (f : M →ₗ[R] N) :
    f.IsWeylLinearMap ↔ f.IsFredholmLinearMap ∧ f.index = 0 := Iff.rfl

/-- Every algebraic Weyl linear map is algebraically Fredholm. -/
theorem IsWeylLinearMap.isFredholmLinearMap {f : M →ₗ[R] N} (hf : f.IsWeylLinearMap) :
    f.IsFredholmLinearMap := hf.1

/-- An endomorphism $T \in \mathrm{End}_R(M)$ over a division ring $R$ is an *algebraic Browder
operator* if it is algebraically Fredholm and has both finite ascent and finite descent. -/
def IsBrowderLinearMap (T : Module.End R M) : Prop :=
  T.IsFredholmLinearMap ∧ T.HasFiniteAscent ∧ T.HasFiniteDescent

/-- Definitional expansion of `LinearMap.IsBrowderLinearMap`. -/
theorem isBrowderLinearMap_def (T : Module.End R M) :
    T.IsBrowderLinearMap = (T.IsFredholmLinearMap ∧ T.HasFiniteAscent ∧ T.HasFiniteDescent) := rfl

@[simp, grind =] theorem isBrowderLinearMap_iff (T : Module.End R M) :
    T.IsBrowderLinearMap ↔ T.IsFredholmLinearMap ∧ T.HasFiniteAscent ∧ T.HasFiniteDescent := Iff.rfl

/-- Every algebraic Browder operator is algebraically Fredholm. -/
theorem IsBrowderLinearMap.isFredholmLinearMap {T : Module.End R M} (hT : T.IsBrowderLinearMap) :
    T.IsFredholmLinearMap := hT.1

/-- The nullity $\alpha(f)$ is finite if and only if $f$ has finite kernel. -/
theorem nullity_lt_top_iff (f : M →ₗ[R] N) : f.nullity < ⊤ ↔ f.HasFiniteKernel :=
  Cardinal.toENat_lt_top.trans Module.rank_lt_aleph0_iff

/-- The deficiency $\beta(f)$ is finite if and only if $f$ has finite cokernel. -/
theorem deficiency_lt_top_iff (f : M →ₗ[R] N) : f.deficiency < ⊤ ↔ f.HasFiniteCokernel :=
  Cardinal.toENat_lt_top.trans Module.rank_lt_aleph0_iff

@[simp, grind =] theorem nullity_eq_top_iff (f : M →ₗ[R] N) :
    f.nullity = ⊤ ↔ ¬ f.HasFiniteKernel := by rw [← not_lt_top_iff, nullity_lt_top_iff]

@[simp, grind =] theorem deficiency_eq_top_iff (f : M →ₗ[R] N) :
    f.deficiency = ⊤ ↔ ¬ f.HasFiniteCokernel := by rw [← not_lt_top_iff, deficiency_lt_top_iff]

@[simp, grind =] theorem nullity_eq_zero_iff (f : M →ₗ[R] N) : f.nullity = 0 ↔ f.ker = ⊥ := by
  rw [nullity_def, Cardinal.toENat_eq_zero, Submodule.rank_eq_zero]

@[simp, grind =] theorem deficiency_eq_zero_iff (f : M →ₗ[R] N) :
    f.deficiency = 0 ↔ f.range = ⊤ := by
  rw [deficiency_def, Cardinal.toENat_eq_zero, rank_zero_iff, Submodule.Quotient.subsingleton_iff]

@[simp, grind =] theorem toNat_nullity_eq_finrank (f : M →ₗ[R] N) :
    f.nullity.toNat = Module.finrank R f.ker := Cardinal.toNat_toENat _

@[simp, grind =] theorem toNat_deficiency_eq_finrank (f : M →ₗ[R] N) :
    f.deficiency.toNat = Module.finrank R (N ⧸ f.range) := Cardinal.toNat_toENat _

/-- Bridge connecting `LinearMap.index` to `LinearMap.nullity` and `LinearMap.deficiency`. -/
theorem index_eq_toNat_nullity_sub_toNat_deficiency (f : M →ₗ[R] N) :
    f.index = (f.nullity.toNat : ℤ) - (f.deficiency.toNat : ℤ) := by
  rw [index_eq_finrank_sub, toNat_nullity_eq_finrank, toNat_deficiency_eq_finrank]

/-- For an algebraically Fredholm map $f$, `f.index ≤ 0` iff $\alpha(f) \le \beta(f)$. -/
theorem IsFredholmLinearMap.index_le_zero_iff {f : M →ₗ[R] N} (hf : f.IsFredholmLinearMap) :
    f.index ≤ 0 ↔ f.nullity ≤ f.deficiency := by
  rw [index_eq_toNat_nullity_sub_toNat_deficiency, sub_nonpos, Int.ofNat_le,
    ← ENat.natCast_le_natCast, ENat.natCast_toNat ((nullity_lt_top_iff f).mpr hf.1).ne,
    ENat.natCast_toNat ((deficiency_lt_top_iff f).mpr hf.2).ne]

/-- For an algebraically Fredholm map $f$, `0 ≤ f.index` iff $\beta(f) \le \alpha(f)$. -/
theorem IsFredholmLinearMap.zero_le_index_iff {f : M →ₗ[R] N} (hf : f.IsFredholmLinearMap) :
    0 ≤ f.index ↔ f.deficiency ≤ f.nullity := by
  rw [index_eq_toNat_nullity_sub_toNat_deficiency, sub_nonneg, Int.ofNat_le,
    ← ENat.natCast_le_natCast, ENat.natCast_toNat ((deficiency_lt_top_iff f).mpr hf.2).ne,
    ENat.natCast_toNat ((nullity_lt_top_iff f).mpr hf.1).ne]

/-- For an algebraically Fredholm map $f$, `f.index = 0` iff $\alpha(f) = \beta(f)$. -/
theorem IsFredholmLinearMap.index_eq_zero_iff {f : M →ₗ[R] N} (hf : f.IsFredholmLinearMap) :
    f.index = 0 ↔ f.nullity = f.deficiency := by
  rw [le_antisymm_iff, hf.index_le_zero_iff, hf.zero_le_index_iff, le_antisymm_iff]

/-- Characterization of algebraic Weyl linear maps by equality of nullity and deficiency. -/
theorem isWeylLinearMap_iff_nullity_eq_deficiency (f : M →ₗ[R] N) :
    f.IsWeylLinearMap ↔ f.IsFredholmLinearMap ∧ f.nullity = f.deficiency :=
  ⟨fun ⟨hf, h0⟩ ↦ ⟨hf, hf.index_eq_zero_iff.mp h0⟩,
    fun ⟨hf, heq⟩ ↦ ⟨hf, hf.index_eq_zero_iff.mpr heq⟩⟩

/-- Finite-kernel linear maps are closed under composition. -/
theorem HasFiniteKernel.comp {g : N →ₗ[R] P} {f : M →ₗ[R] N}
    (hg : g.HasFiniteKernel) (hf : f.HasFiniteKernel) : (g ∘ₗ f).HasFiniteKernel := by
  have : Module.Finite R g.ker := hg; have : Module.Finite R f.ker := hf
  rw [hasFiniteKernel_iff, ker_comp]; infer_instance

/-- Finite-cokernel linear maps are closed under composition. -/
theorem HasFiniteCokernel.comp {g : N →ₗ[R] P} {f : M →ₗ[R] N}
    (hg : g.HasFiniteCokernel) (hf : f.HasFiniteCokernel) : (g ∘ₗ f).HasFiniteCokernel := by
  have : Module.Finite R (P ⧸ g.range) := hg; have : Module.Finite R (N ⧸ f.range) := hf
  rw [hasFiniteCokernel_iff, range_comp]; infer_instance

/-- Algebraically Fredholm linear maps are closed under composition. -/
theorem IsFredholmLinearMap.comp {g : N →ₗ[R] P} {f : M →ₗ[R] N}
    (hg : g.IsFredholmLinearMap) (hf : f.IsFredholmLinearMap) : (g ∘ₗ f).IsFredholmLinearMap :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- Index additivity for composable algebraically Fredholm linear maps. -/
theorem IsFredholmLinearMap.index_comp {g : N →ₗ[R] P} {f : M →ₗ[R] N}
    (hg : g.IsFredholmLinearMap) (hf : f.IsFredholmLinearMap) :
    (g ∘ₗ f).index = g.index + f.index :=
  let _ : Module.Finite R f.ker := hf.1; let _ : Module.Finite R g.ker := hg.1
  let _ : Module.Finite R (N ⧸ f.range) := hf.2; let _ : Module.Finite R (P ⧸ g.range) := hg.2
  LinearMap.index_comp g f

/-- Algebraic Weyl linear maps are closed under composition. -/
theorem IsWeylLinearMap.comp {g : N →ₗ[R] P} {f : M →ₗ[R] N}
    (hg : g.IsWeylLinearMap) (hf : f.IsWeylLinearMap) : (g ∘ₗ f).IsWeylLinearMap :=
  ⟨hg.1.comp hf.1, by rw [hg.1.index_comp hf.1, hg.2, hf.2, add_zero]⟩

/-- Commuting algebraic Browder operators are closed under composition. -/
theorem IsBrowderLinearMap.comp_of_commute {S T : Module.End R M}
    (hST : Commute S T) (hS : S.IsBrowderLinearMap) (hT : T.IsBrowderLinearMap) :
    (S ∘ₗ T).IsBrowderLinearMap := by
  rcases hS with ⟨hSF, ⟨p, hp⟩, ⟨r, hr⟩⟩; rcases hT with ⟨hTF, ⟨q, hq⟩, ⟨s, hs⟩⟩
  exact ⟨hSF.comp hTF, ⟨_, hasAscentAt_mul_of_commute hST hp hq⟩,
    ⟨_, hasDescentAt_mul_of_commute hST hr hs⟩⟩

/-- Direct products of algebraically Fredholm linear maps are algebraically Fredholm. -/
theorem IsFredholmLinearMap.prodMap {f : M →ₗ[R] N} {g : P →ₗ[R] Q}
    (hf : f.IsFredholmLinearMap) (hg : g.IsFredholmLinearMap) :
    (f.prodMap g).IsFredholmLinearMap := by
  have : Module.Finite R f.ker := hf.1; have : Module.Finite R g.ker := hg.1
  have : Module.Finite R (N ⧸ f.range) := hf.2; have : Module.Finite R (Q ⧸ g.range) := hg.2
  exact ⟨(hasFiniteKernel_iff _).mpr
      (ker_prodMap f g ▸ Module.Finite.equiv (Submodule.prodEquiv f.ker g.ker).symm),
    (hasFiniteCokernel_iff _).mpr
      (range_prodMap f g ▸ Module.Finite.equiv (Submodule.quotientProdEquiv f.range g.range).symm)⟩

private lemma index_prodMap_of_fredholm {f : M →ₗ[R] N} {g : P →ₗ[R] Q}
    (hf : f.IsFredholmLinearMap) (hg : g.IsFredholmLinearMap) :
    (f.prodMap g).index = f.index + g.index :=
  let _ : Module.Finite R f.ker := hf.1; let _ : Module.Finite R g.ker := hg.1
  let _ : Module.Finite R (N ⧸ f.range) := hf.2; let _ : Module.Finite R (Q ⧸ g.range) := hg.2
  LinearMap.index_prodMap f g

/-- Direct products of algebraic Weyl linear maps are algebraic Weyl. -/
theorem IsWeylLinearMap.prodMap {f : M →ₗ[R] N} {g : P →ₗ[R] Q}
    (hf : f.IsWeylLinearMap) (hg : g.IsWeylLinearMap) : (f.prodMap g).IsWeylLinearMap :=
  ⟨hf.1.prodMap hg.1, by rw [index_prodMap_of_fredholm hf.1 hg.1, hf.2, hg.2, add_zero]⟩

private lemma finite_ker_pow {T : Module.End R M} (hT : T.HasFiniteKernel) :
    ∀ n : ℕ, (T ^ n).HasFiniteKernel
  | 0 => by rw [pow_zero, Module.End.one_eq_id, hasFiniteKernel_iff, ker_id]; infer_instance
  | n + 1 => pow_succ' T n ▸ hT.comp (finite_ker_pow hT n)

private lemma finite_quotient_range_pow {T : Module.End R M} (hT : T.HasFiniteCokernel) :
    ∀ n : ℕ, (T ^ n).HasFiniteCokernel
  | 0 => by rw [pow_zero, Module.End.one_eq_id, hasFiniteCokernel_iff, range_id]; infer_instance
  | n + 1 => pow_succ' T n ▸ hT.comp (finite_quotient_range_pow hT n)

/-- If $T \in \mathrm{End}_R(M)$ has finite cokernel and finite ascent, then $T$ has finite
kernel. -/
theorem hasFiniteKernel_of_hasFiniteCokernel_of_hasFiniteAscent {T : Module.End R M}
    (hcoker : T.HasFiniteCokernel) (hasc : T.HasFiniteAscent) : T.HasFiniteKernel := by
  obtain ⟨p, hp⟩ := hasc
  have : Module.Finite R (M ⧸ (T ^ p).range) := finite_quotient_range_pow hcoker p
  refine FiniteDimensional.of_injective ((T ^ p).range.mkQ.domRestrict T.ker) (ker_eq_bot.mp ?_)
  rw [Submodule.eq_bot_iff]; rintro ⟨x, hx⟩ hfx
  rw [mem_ker, domRestrict_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hfx
  exact Subtype.ext (Submodule.disjoint_def.mp (hp.disjoint_ker_pow_range_pow 1) x
    (by simpa [pow_one] using hx) hfx)

/-- If $T \in \mathrm{End}_R(M)$ has finite kernel and finite descent, then $T$ has finite
cokernel. -/
theorem hasFiniteCokernel_of_hasFiniteKernel_of_hasFiniteDescent {T : Module.End R M}
    (hker : T.HasFiniteKernel) (hdsc : T.HasFiniteDescent) : T.HasFiniteCokernel := by
  obtain ⟨q, hq⟩ := hdsc
  have : Module.Finite R (T ^ q).ker := finite_ker_pow hker q
  refine Module.Finite.of_surjective (T.range.mkQ.domRestrict (T ^ q).ker) fun z ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rcases Submodule.mem_sup.mp ((pow_one T ▸ (hq.codisjoint_ker_pow_range_pow 1).eq_top) ▸
      Submodule.mem_top : x ∈ (T ^ q).ker ⊔ T.range) with ⟨u, hu, v, hv, rfl⟩
  exact ⟨⟨u, hu⟩, by simp [(Submodule.Quotient.mk_eq_zero _).mpr hv]⟩

private lemma fredholm_pow_step {T : Module.End R M} (hT : T.IsFredholmLinearMap) (n : ℕ) :
    (Module.finrank R (T ^ (n + 1)).ker : ℤ) - Module.finrank R (M ⧸ (T ^ (n + 1)).range) =
        T.index + ((Module.finrank R (T ^ n).ker : ℤ) - Module.finrank R (M ⧸ (T ^ n).range)) ∧
      Module.finrank R (T ^ n).ker ≤ Module.finrank R (T ^ (n + 1)).ker ∧
      Module.finrank R (M ⧸ (T ^ n).range) ≤ Module.finrank R (M ⧸ (T ^ (n + 1)).range) := by
  have : FiniteDimensional R (T ^ (n + 1)).ker := finite_ker_pow hT.1 (n + 1)
  have : FiniteDimensional R (M ⧸ (T ^ (n + 1)).range) := finite_quotient_range_pow hT.2 (n + 1)
  have hstep : (T ^ (n + 1)).index = T.index + (T ^ n).index :=
    pow_succ' T n ▸ hT.index_comp ⟨finite_ker_pow hT.1 n, finite_quotient_range_pow hT.2 n⟩
  rw [(T ^ (n + 1)).index_eq_finrank_sub, (T ^ n).index_eq_finrank_sub] at hstep
  exact ⟨hstep,
    finrank_le_finrank_of_injective
      (Submodule.inclusion_injective (T.iterateKer.monotone (Nat.le_succ n))),
    finrank_le_finrank_of_surjective
      (Submodule.factor_surjective (T.iterateRange.monotone (Nat.le_succ n)))⟩

/-- Aiena's unconditional $\mathbb{N}_\infty$ ascent inequality: finite ascent implies
$\alpha(T) \le \beta(T)$. -/
theorem nullity_le_deficiency_of_hasFiniteAscent {T : Module.End R M} (hasc : T.HasFiniteAscent) :
    T.nullity ≤ T.deficiency := by
  by_cases hβ : T.HasFiniteCokernel
  · have hT : T.IsFredholmLinearMap :=
      ⟨hasFiniteKernel_of_hasFiniteCokernel_of_hasFiniteAscent hβ hasc, hβ⟩
    obtain ⟨p, hp⟩ := hasc; obtain ⟨hstep, _, hc_le⟩ := fredholm_pow_step hT p
    have : Module.finrank R (T ^ p).ker = Module.finrank R (T ^ (p + 1)).ker := by rw [hp]
    exact hT.index_le_zero_iff.mp (by omega)
  · exact (deficiency_eq_top_iff T).mpr hβ ▸ le_top

/-- Aiena's unconditional $\mathbb{N}_\infty$ descent inequality: finite descent implies
$\beta(T) \le \alpha(T)$. -/
theorem deficiency_le_nullity_of_hasFiniteDescent {T : Module.End R M}
    (hdsc : T.HasFiniteDescent) : T.deficiency ≤ T.nullity := by
  by_cases hα : T.HasFiniteKernel
  · have hT : T.IsFredholmLinearMap :=
      ⟨hα, hasFiniteCokernel_of_hasFiniteKernel_of_hasFiniteDescent hα hdsc⟩
    obtain ⟨q, hq⟩ := hdsc; obtain ⟨hstep, hk_le, _⟩ := fredholm_pow_step hT q
    have := (Submodule.quotEquivOfEq _ _ hq).finrank_eq; exact hT.zero_le_index_iff.mp (by omega)
  · exact (nullity_eq_top_iff T).mpr hα ▸ le_top

/-- Every algebraic Browder operator satisfies $\alpha(T) = \beta(T)$. -/
theorem IsBrowderLinearMap.nullity_eq_deficiency {T : Module.End R M}
    (hT : T.IsBrowderLinearMap) : T.nullity = T.deficiency :=
  le_antisymm (nullity_le_deficiency_of_hasFiniteAscent hT.2.1)
    (deficiency_le_nullity_of_hasFiniteDescent hT.2.2)

/-- Every algebraic Browder operator has Fredholm index $0$. -/
theorem IsBrowderLinearMap.index_eq_zero {T : Module.End R M} (hT : T.IsBrowderLinearMap) :
    T.index = 0 := hT.1.index_eq_zero_iff.mpr hT.nullity_eq_deficiency

/-- Every algebraic Browder operator is an algebraic Weyl operator. -/
theorem IsBrowderLinearMap.isWeylLinearMap {T : Module.End R M} (hT : T.IsBrowderLinearMap) :
    T.IsWeylLinearMap := ⟨hT.1, hT.index_eq_zero⟩

/-- Aiena's index inequality for nonnegative Fredholm index: if $T \in \mathrm{End}_R(M)$ is
algebraically Fredholm with `0 ≤ T.index`, then $\mathrm{dsc}(T) \le \mathrm{asc}(T)$. -/
theorem IsFredholmLinearMap.descent_le_ascent_of_index_nonneg {T : Module.End R M}
    (hT : T.IsFredholmLinearMap) (hind : 0 ≤ T.index) : T.descent ≤ T.ascent := by
  refine le_sInf ?_; rintro _ ⟨p, hp, rfl⟩
  have : FiniteDimensional R (M ⧸ (T ^ p).range) := finite_quotient_range_pow hT.2 p
  have : FiniteDimensional R (M ⧸ (T ^ (p + 1)).range) := finite_quotient_range_pow hT.2 (p + 1)
  obtain ⟨hstep, _, hc_le⟩ := fredholm_pow_step hT p
  have hk_eq : Module.finrank R (T ^ p).ker = Module.finrank R (T ^ (p + 1)).ker := by rw [hp]
  have hle : (T ^ (p + 1)).range ≤ (T ^ p).range := T.iterateRange.monotone (Nat.le_succ p)
  have hinj := (injective_iff_surjective_of_finrank_eq_finrank (by omega)).mpr
    (Submodule.factor_surjective hle)
  refine (descent_le_natCast_iff T p).mpr (le_antisymm (fun y hy ↦ ?_) hle)
  exact (Submodule.Quotient.mk_eq_zero _).mp
    (hinj (((Submodule.Quotient.mk_eq_zero _).mpr hy).trans (map_zero _).symm))

/-- Aiena's index inequality for nonpositive Fredholm index: if $T \in \mathrm{End}_R(M)$ is
algebraically Fredholm with `T.index ≤ 0`, then $\mathrm{asc}(T) \le \mathrm{dsc}(T)$. -/
theorem IsFredholmLinearMap.ascent_le_descent_of_index_nonpos {T : Module.End R M}
    (hT : T.IsFredholmLinearMap) (hind : T.index ≤ 0) : T.ascent ≤ T.descent := by
  refine le_sInf ?_; rintro _ ⟨q, hq, rfl⟩
  have : FiniteDimensional R (T ^ (q + 1)).ker := finite_ker_pow hT.1 (q + 1)
  obtain ⟨hstep, hk_le, _⟩ := fredholm_pow_step hT q
  have hc_eq := (Submodule.quotEquivOfEq _ _ hq).finrank_eq
  exact (ascent_le_natCast_iff T q).mpr
    (Submodule.eq_of_le_of_finrank_eq (T.iterateKer.monotone (Nat.le_succ q)) (by omega))

/-- Every algebraic Weyl endomorphism satisfies $\mathrm{asc}(T) = \mathrm{dsc}(T)$ in
$\mathbb{N}_\infty$. -/
theorem IsWeylLinearMap.ascent_eq_descent {T : Module.End R M} (hT : T.IsWeylLinearMap) :
    T.ascent = T.descent :=
  le_antisymm (hT.1.ascent_le_descent_of_index_nonpos hT.2.le)
    (hT.1.descent_le_ascent_of_index_nonneg hT.2.ge)

end DivisionRing

end LinearMap

section Witnesses
namespace Module.End
section Semiring
variable {R : Type*} [Semiring R]

/-- The Jordan-block nilpotent shift $(v_0, v_1) \mapsto (v_1, 0)$ on $\mathrm{Fin}\,2 \to R$. -/
def nilpotentShift : Module.End R (Fin 2 → R) :=
  LinearMap.pi fun i ↦ if i = 0 then LinearMap.proj 1 else 0

/-- Coordinatewise definitional expansion of `Module.End.nilpotentShift`. -/
theorem nilpotentShift_def (v : Fin 2 → R) (i : Fin 2) :
    nilpotentShift v i = if i = 0 then v 1 else 0 := by fin_cases i <;> rfl

@[simp, grind =] theorem nilpotentShift_apply_zero (v : Fin 2 → R) : nilpotentShift v 0 = v 1 := rfl

@[simp, grind =] theorem nilpotentShift_apply_one (v : Fin 2 → R) : nilpotentShift v 1 = 0 := rfl

@[simp, grind =] theorem nilpotentShift_sq :
    (nilpotentShift : Module.End R (Fin 2 → R)) ^ 2 = 0 := by ext v i; fin_cases i <;> simp [sq]

/-- Over a nontrivial semiring $R$, `Module.End.nilpotentShift` has ascent $2$. -/
@[simp, grind =] theorem ascent_nilpotentShift [Nontrivial R] :
    ascent (nilpotentShift : Module.End R (Fin 2 → R)) = 2 := by
  refine (ascent_eq_natCast_iff (nilpotentShift : Module.End R (Fin 2 → R)) 2).mpr
    ⟨by rw [hasAscentAt_iff, pow_succ _ 2]; simp, fun m hm ↦ ?_⟩
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · rw [hasAscentAt_iff, pow_zero, zero_add, pow_one, one_eq_id, LinearMap.ker_id]; intro h
    have h0 : (fun i : Fin 2 ↦ if i = 0 then (1 : R) else 0) ∈
        LinearMap.ker (nilpotentShift : Module.End R (Fin 2 → R)) := by ext i; fin_cases i <;> simp
    rw [← h, Submodule.mem_bot] at h0; exact one_ne_zero (α := R) (by simpa using congrFun h0 0)
  · rw [hasAscentAt_iff, pow_one, nilpotentShift_sq, LinearMap.ker_zero]; intro h
    have h1 : (1 : Fin 2 → R) ∈ LinearMap.ker (nilpotentShift : Module.End R (Fin 2 → R)) :=
      by rw [h]; exact Submodule.mem_top
    exact one_ne_zero (α := R) (by simpa using congrFun (LinearMap.mem_ker.mp h1) 0)

/-- Over a nontrivial semiring $R$, `Module.End.nilpotentShift` has descent $2$. -/
@[simp, grind =] theorem descent_nilpotentShift [Nontrivial R] :
    descent (nilpotentShift : Module.End R (Fin 2 → R)) = 2 := by
  refine (descent_eq_natCast_iff (nilpotentShift : Module.End R (Fin 2 → R)) 2).mpr
    ⟨by rw [hasDescentAt_iff, pow_succ _ 2]; simp, fun m hm ↦ ?_⟩
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · rw [hasDescentAt_iff, pow_zero, zero_add, pow_one, one_eq_id, LinearMap.range_id]; intro h
    obtain ⟨v, hv⟩ : (1 : Fin 2 → R) ∈ LinearMap.range (nilpotentShift (R := R)) :=
      by rw [← h]; exact Submodule.mem_top
    exact zero_ne_one (α := R) (by simpa using congrFun hv 1)
  · rw [hasDescentAt_iff, pow_one, nilpotentShift_sq, LinearMap.range_zero]; intro h
    have h1 : nilpotentShift (1 : Fin 2 → R) ∈ (⊥ : Submodule R (Fin 2 → R)) :=
      by rw [← h]; exact ⟨1, rfl⟩
    exact one_ne_zero (α := R) (by simpa using congrFun ((Submodule.mem_bot R).mp h1) 0)

/-- The unilateral right shift on $\mathbb{N} \to_0 R$, sending `Finsupp.single n a` to
`Finsupp.single (n + 1) a`. -/
noncomputable def finsuppRightShift : Module.End R (ℕ →₀ R) := Finsupp.lmapDomain R R Nat.succ

/-- Definitional expansion of `Module.End.finsuppRightShift`. -/
theorem finsuppRightShift_def :
    (finsuppRightShift : Module.End R (ℕ →₀ R)) = Finsupp.lmapDomain R R Nat.succ := rfl

@[simp, grind =] theorem finsuppRightShift_single (n : ℕ) (a : R) :
    finsuppRightShift (Finsupp.single n a) = Finsupp.single (n + 1) a := Finsupp.mapDomain_single

@[simp, grind =] theorem finsuppRightShift_apply_zero (f : ℕ →₀ R) : finsuppRightShift f 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range f 0 (by simp)

@[simp, grind =] theorem finsuppRightShift_apply_succ (f : ℕ →₀ R) (n : ℕ) :
    finsuppRightShift f (n + 1) = f n := by
  induction f using Finsupp.induction_linear <;> simp_all [Finsupp.single_apply]

/-- The unilateral left shift on $\mathbb{N} \to_0 R$, sending $f$ to $n \mapsto f(n + 1)$. -/
noncomputable def finsuppLeftShift : Module.End R (ℕ →₀ R) where
  toFun f := Finsupp.comapDomain Nat.succ f Nat.succ_injective.injOn
  map_add' f g := Finsupp.comapDomain_add f g _ _ _
  map_smul' c f := Finsupp.comapDomain_smul c f _

/-- Definitional expansion of `Module.End.finsuppLeftShift`. -/
theorem finsuppLeftShift_def (f : ℕ →₀ R) :
    finsuppLeftShift f = Finsupp.comapDomain Nat.succ f Nat.succ_injective.injOn := rfl

@[simp, grind =] theorem finsuppLeftShift_apply (f : ℕ →₀ R) (n : ℕ) :
    finsuppLeftShift f n = f (n + 1) := rfl

@[simp, grind =] theorem finsuppLeftShift_comp_finsuppRightShift :
    (finsuppLeftShift : Module.End R (ℕ →₀ R)) ∘ₗ finsuppRightShift = LinearMap.id := by
  ext n k; simp [Finsupp.single_apply]

private lemma leftInverse_finsuppShifts :
    Function.LeftInverse (finsuppLeftShift : Module.End R (ℕ →₀ R)) finsuppRightShift :=
  LinearMap.congr_fun finsuppLeftShift_comp_finsuppRightShift

/-- The unilateral left shift on $\mathbb{N} \to_0 R$ has descent $0$. -/
@[simp, grind =] theorem descent_finsuppLeftShift :
    descent (finsuppLeftShift : Module.End R (ℕ →₀ R)) = 0 :=
  (descent_eq_zero_iff _).mpr (LinearMap.range_eq_top.mpr leftInverse_finsuppShifts.surjective)

/-- The unilateral right shift on $\mathbb{N} \to_0 R$ has ascent $0$. -/
@[simp, grind =] theorem ascent_finsuppRightShift :
    ascent (finsuppRightShift : Module.End R (ℕ →₀ R)) = 0 :=
  (ascent_eq_zero_iff _).mpr ((Submodule.eq_bot_iff _).mpr fun _ hf ↦
    leftInverse_finsuppShifts.injective (hf.trans (map_zero _).symm))

/-- Over a nontrivial semiring $R$, the unilateral left shift on $\mathbb{N} \to_0 R$ has infinite
ascent. -/
@[simp, grind =] theorem ascent_finsuppLeftShift [Nontrivial R] :
    ascent (finsuppLeftShift : Module.End R (ℕ →₀ R)) = ⊤ := by
  rw [ascent_eq_top_iff, hasFiniteAscent_iff]; rintro ⟨p, hp⟩
  obtain ⟨y, hy⟩ :=
    iterate_surjective leftInverse_finsuppShifts.surjective p (Finsupp.single 0 (1 : R))
  have hy1 : y ∈ LinearMap.ker ((finsuppLeftShift : Module.End R (ℕ →₀ R)) ^ (p + 1)) := by
    rw [LinearMap.mem_ker, pow_succ', _root_.mul_apply_eq_comp, hy]; ext; simp
  rw [← hp, LinearMap.mem_ker, hy] at hy1
  exact one_ne_zero (α := R) (by simpa using Finsupp.ext_iff.mp hy1 0)

/-- Over a nontrivial semiring $R$, the unilateral right shift on $\mathbb{N} \to_0 R$ has infinite
descent. -/
@[simp, grind =] theorem descent_finsuppRightShift [Nontrivial R] :
    descent (finsuppRightShift : Module.End R (ℕ →₀ R)) = ⊤ := by
  rw [descent_eq_top_iff, hasFiniteDescent_iff]; rintro ⟨q, hq⟩
  obtain ⟨g, hg⟩ : ((finsuppRightShift : Module.End R (ℕ →₀ R)) ^ q) (Finsupp.single 0 (1 : R)) ∈
      LinearMap.range ((finsuppRightShift : Module.End R (ℕ →₀ R)) ^ (q + 1)) :=
    hq ▸ ⟨Finsupp.single 0 1, rfl⟩
  rw [pow_succ, _root_.mul_apply_eq_comp] at hg
  exact zero_ne_one (α := R) (by
    simpa using Finsupp.ext_iff.mp (iterate_injective leftInverse_finsuppShifts.injective q hg) 0)

end Semiring
end Module.End

namespace LinearMap
open Module.End
section DivisionRing
variable {R : Type*} [DivisionRing R]

/-- Over a division ring $R$, `Module.End.nilpotentShift` is an algebraic Browder operator. -/
theorem isBrowderLinearMap_nilpotentShift :
    (nilpotentShift : Module.End R (Fin 2 → R)).IsBrowderLinearMap :=
  ⟨⟨inferInstanceAs (Module.Finite R _), inferInstanceAs (Module.Finite R _)⟩,
    hasFiniteAscent_of_isNoetherian _, hasFiniteDescent_of_isArtinian _⟩

private noncomputable def kerFinsuppLeftShiftEquiv :
    (finsuppLeftShift : Module.End R (ℕ →₀ R)).ker ≃ₗ[R] R where
  toFun u := u.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨Finsupp.single 0 r, by rw [mem_ker]; ext; simp⟩
  left_inv u := by
    ext (_ | k) <;> simp [show ∀ k, u.val (k + 1) =
      0 from Finsupp.ext_iff.mp (mem_ker.mp u.property)]
  right_inv _ := by simp

/-- Over a division ring $R$, the unilateral left shift has Fredholm index $1$. -/
@[simp, grind =] theorem index_finsuppLeftShift :
    (finsuppLeftShift : Module.End R (ℕ →₀ R)).index = 1 := by
  rw [index_of_surjective leftInverse_finsuppShifts.surjective,
    (kerFinsuppLeftShiftEquiv (R := R)).finrank_eq, Module.finrank_self, Nat.cast_one]

/-- Over a division ring $R$, the unilateral left shift on $\mathbb{N} \to_0 R$ is algebraically
Fredholm. -/
theorem isFredholmLinearMap_finsuppLeftShift :
    (finsuppLeftShift : Module.End R (ℕ →₀ R)).IsFredholmLinearMap :=
  ⟨Module.Finite.equiv (kerFinsuppLeftShiftEquiv (R := R)).symm, by
    rw [hasFiniteCokernel_iff, range_eq_top.mpr leftInverse_finsuppShifts.surjective]
    infer_instance⟩

/-- Over a division ring $R$, the unilateral left shift is Fredholm of index $1$, hence not
Weyl. -/
theorem not_isWeylLinearMap_finsuppLeftShift :
    ¬ (finsuppLeftShift : Module.End R (ℕ →₀ R)).IsWeylLinearMap :=
  fun ⟨_, h⟩ ↦ one_ne_zero (index_finsuppLeftShift.symm.trans h)

private noncomputable def cokerFinsuppRightShiftEquiv :
    ((ℕ →₀ R) ⧸ (finsuppRightShift : Module.End R (ℕ →₀ R)).range) ≃ₗ[R] R := by
  have hrg : (finsuppRightShift : Module.End R (ℕ →₀ R)).range =
      ker (FunLike.evalLinearMap R (ℕ →₀ R) 0) :=
    Submodule.ext fun g ↦ ⟨fun ⟨f, hf⟩ ↦ hf ▸ finsuppRightShift_apply_zero f, fun hg0 ↦
      ⟨finsuppLeftShift g, Finsupp.ext fun
        | 0 => (finsuppRightShift_apply_zero _).trans (mem_ker.mp hg0).symm | _ + 1 => by simp⟩⟩
  exact (Submodule.quotEquivOfEq _ _ hrg).trans
    ((FunLike.evalLinearMap R (ℕ →₀ R) 0).quotKerEquivOfSurjective
      fun r ↦ ⟨Finsupp.single 0 r, by simp⟩)

/-- Over a division ring $R$, the unilateral right shift has Fredholm index $-1$. -/
@[simp, grind =] theorem index_finsuppRightShift :
    (finsuppRightShift : Module.End R (ℕ →₀ R)).index = -1 := by
  rw [index_of_injective leftInverse_finsuppShifts.injective,
    (cokerFinsuppRightShiftEquiv (R := R)).finrank_eq, Module.finrank_self, Nat.cast_one]

/-- Over a division ring $R$, the unilateral right shift on $\mathbb{N} \to_0 R$ is algebraically
Fredholm. -/
theorem isFredholmLinearMap_finsuppRightShift :
    (finsuppRightShift : Module.End R (ℕ →₀ R)).IsFredholmLinearMap :=
  ⟨by rw [hasFiniteKernel_iff, ker_eq_bot.mpr leftInverse_finsuppShifts.injective]; infer_instance,
    Module.Finite.equiv (cokerFinsuppRightShiftEquiv (R := R)).symm⟩

/-- Over a division ring $R$, the unilateral right shift is Fredholm of index $-1$, hence not
Weyl. -/
theorem not_isWeylLinearMap_finsuppRightShift :
    ¬ (finsuppRightShift : Module.End R (ℕ →₀ R)).IsWeylLinearMap :=
  fun ⟨_, h⟩ ↦ neg_ne_zero.mpr one_ne_zero (index_finsuppRightShift.symm.trans h)

/-- The direct sum $L \times S$ on $(\mathbb{N} \to_0 R) \times (\mathbb{N} \to_0 R)$ is an
algebraic Weyl operator. -/
theorem isWeylLinearMap_finsuppLeftShift_prodMap :
    ((finsuppLeftShift : Module.End R (ℕ →₀ R)).prodMap finsuppRightShift).IsWeylLinearMap :=
  let hL := isFredholmLinearMap_finsuppLeftShift (R := R)
  let hS := isFredholmLinearMap_finsuppRightShift (R := R)
  ⟨hL.prodMap hS, by
    rw [index_prodMap_of_fredholm hL hS, index_finsuppLeftShift, index_finsuppRightShift]; rfl⟩

/-- The direct sum $L \times S$ on $(\mathbb{N} \to_0 R) \times (\mathbb{N} \to_0 R)$ is Weyl but
not Browder, strictly separating `LinearMap.IsWeylLinearMap` from `LinearMap.IsBrowderLinearMap`. -/
theorem not_isBrowderLinearMap_finsuppLeftShift_prodMap :
    ¬ ((finsuppLeftShift : Module.End R (ℕ →₀ R)).prodMap finsuppRightShift).IsBrowderLinearMap :=
  fun h ↦ ((ascent_lt_top_iff _).mpr h.2.1).ne (by simp)

/-- The zero operator on $\mathbb{N} \to_0 R$ is not algebraically Fredholm. -/
theorem not_isFredholmLinearMap_zero_finsupp :
    ¬ (0 : Module.End R (ℕ →₀ R)).IsFredholmLinearMap := by
  rintro ⟨hker, _⟩; rw [hasFiniteKernel_iff, ker_zero] at hker
  have := Module.Finite.equiv (Submodule.topEquiv (R := R) (M := ℕ →₀ R))
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ R _)
  exact not_finite ℕ

end DivisionRing

/-- Concrete rational separation witness: on $(\mathbb{N} \to_0 \mathbb{Q}) \times
(\mathbb{N} \to_0 \mathbb{Q})$, there exists an algebraic Weyl endomorphism that is not
algebraically Browder. -/
theorem exists_isWeylLinearMap_and_not_isBrowderLinearMap_rat :
    ∃ T : Module.End ℚ ((ℕ →₀ ℚ) × (ℕ →₀ ℚ)), T.IsWeylLinearMap ∧ ¬ T.IsBrowderLinearMap :=
  ⟨finsuppLeftShift.prodMap finsuppRightShift, isWeylLinearMap_finsuppLeftShift_prodMap,
    not_isBrowderLinearMap_finsuppLeftShift_prodMap⟩

end LinearMap
end Witnesses
