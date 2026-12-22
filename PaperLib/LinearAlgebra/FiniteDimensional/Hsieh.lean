module

public import PaperLib.LinearAlgebra.FiniteDimensional.GrassmannScheme

/-!
# Hsieh's $q$-Erdős–Ko–Rado Theorem and Spectral Equality Rigidity for Subspace Families

This module proves the vector-space ($q$-analogue) Erdős–Ko–Rado theorem of Hsieh (1975),
Frankl–Wilson (1986), and Newman–Godsil–Meagher via the spectral theory of the Grassmann scheme
developed in `PaperLib.LinearAlgebra.FiniteDimensional.GrassmannScheme`:

- **Intersecting, star, and hyperplane co-star subspace families**: `Submodule.IsIntersectingFamily`
  ($A \sqcap B \ne \bot$ for all $A, B \in \mathcal{F}$), `Submodule.IsStarSubspaceFamily`
  (existence of a $1$-dimensional line $L \le V$ contained in every member of $\mathcal{F}$, bridged
  to `Projectivization F V`), the canonical $k$-uniform star `Submodule.starSubspaceSet` of size
  $\binom{\dim_F V - 1}{k - 1}_q$, and the hyperplane co-star `Submodule.hyperplaneSubspaceSet`
  certifying non-star equality at the middle dimension $\dim_F V = 2k$ ($k \ge 2$).
- **Subspace Hoffman bound and harmonic degree-$1$ reduction**: for any finite division ring $F$ of
  cardinality $q = |F|$, any finite $F$-vector space $V$ of dimension $n = \dim_F V$ with
  $1 \le k$ and $2k \le n$, and any $k$-uniform intersecting family $\mathcal{F}$,
  `#ℱ ≤ qBinom q (n - 1) (k - 1)`, and equality forces every harmonic component $f_i$ ($2 \le i \le
  k$) of `GrassmannScheme.sliceIndicator ℱ k` to vanish (`sliceIndicator ℱ k ∈ inclSubspace k 1`).
- **Injectivity of $W_{1, k}^{\top}$ and strict star rigidity for $2k < \dim_F V$**: whenever
  $1 \le k$ and $k + 1 \le \dim_F V$, `GrassmannScheme.inclOpAdj 1 k` is injective; consequently,
  for $2k < \dim_F V$, a $k$-uniform intersecting family attains $\binom{\dim_F V - 1}{k - 1}_q$ if
  and only if it is the full star centered at a projective point $p \in \mathbb{P}_F(V)$.
- **`Nat.card` and Grassmannian bridges and `[Nontrivial]` witnesses**: transport to
  `Set (Submodule F V)` under `[Finite F] [FiniteDimensional F V]`, `Grassmannian F k V`, and
  `TauCeti.finiteGrassmannian`, together with concrete witnesses over $\mathbb{F}_2^4$ and
  $\mathbb{F}_2^5$.

## Main declarations

- `Submodule.IsIntersectingFamily`, `Submodule.IsStarSubspaceFamily`, `Submodule.starSubspaceSet`,
  `Submodule.hyperplaneSubspaceSet`, `Submodule.isStarSubspaceFamily_iff_exists_projectivization`,
  `Submodule.natCard_starSubspaceSet`, `Submodule.card_filter_starSubspace`: intersecting, star, and
  hyperplane co-star subspace families and their cardinalities.
- `GrassmannScheme.disjOp_self_inner_sliceIndicator_eq_zero`,
  `GrassmannScheme.card_le_qBinom_pred_of_isIntersectingFamily`,
  `GrassmannScheme.harmonic_eq_zero_of_two_le_of_card_eq`,
  `GrassmannScheme.sliceIndicator_mem_inclSubspace_one_of_card_eq`: spectral Hoffman upper bound and
  harmonic degree-$1$ reduction at equality.
- `GrassmannScheme.inclOpAdj_one_injective`,
  `Submodule.isStarSubspaceFamily_of_card_eq_qBinom_pred`,
  `Submodule.card_eq_qBinom_pred_iff_exists_line`,
  `Submodule.natCard_le_qBinom_pred_of_isIntersectingFamily`,
  `Submodule.natCard_eq_qBinom_pred_iff_exists_starSubspaceSet`,
  `GrassmannScheme.card_grassmannian_intersecting_le`,
  `GrassmannScheme.card_finiteGrassmannian_intersecting_le`: strict star rigidity for
  $2k < \dim_F V$ and `Nat.card` / Grassmannian corollaries.
- `Submodule.not_isStarSubspaceFamily_hyperplaneSubspaceSet`,
  `Submodule.exists_hyperplane_extremal_non_star_zmod_two_fin_four`,
  `Submodule.exists_star_rigidity_witness_zmod_two_fin_five`: middle-dimension non-star sharpness
  and `[Nontrivial]` witnesses.

## References

* Yunjing Shan, Junling Zhou, *On cover-free families of finite vector spaces*, arXiv:2407.20614
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

/-! ### 1. Intersecting, star, and hyperplane co-star subspace families -/

namespace Submodule

section FamilyPredicates

/-- A family $\mathcal{F}$ of submodules of $V$ is *intersecting* if every pair $A, B \in
\mathcal{F}$ has nontrivial intersection $A \sqcap B \ne \bot$. -/
def IsIntersectingFamily {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    (ℱ : Set (Submodule F V)) : Prop :=
  ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ⊓ B ≠ ⊥

/-- Definitional unfolding of `Submodule.IsIntersectingFamily`. -/
theorem isIntersectingFamily_def {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    (ℱ : Set (Submodule F V)) :
    IsIntersectingFamily ℱ = (∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ⊓ B ≠ ⊥) :=
  rfl

@[simp, grind =]
theorem isIntersectingFamily_iff {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    {ℱ : Set (Submodule F V)} :
    IsIntersectingFamily ℱ ↔ ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ⊓ B ≠ ⊥ :=
  Iff.rfl

/-- A family of submodules over a semiring is intersecting iff no two of its members are
disjoint. -/
theorem isIntersectingFamily_iff_not_disjoint {F V : Type*} [Semiring F] [AddCommMonoid V]
    [Module F V] {ℱ : Set (Submodule F V)} :
    IsIntersectingFamily ℱ ↔ ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → ¬ Disjoint A B := by
  simp_rw [isIntersectingFamily_iff, disjoint_iff]

/-- The empty family of submodules is vacuously intersecting. -/
theorem isIntersectingFamily_empty {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] :
    IsIntersectingFamily (∅ : Set (Submodule F V)) :=
  fun _ hA ↦ False.elim hA

/-- Any subfamily of an intersecting family of submodules is intersecting. -/
theorem IsIntersectingFamily.mono {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    {ℱ₁ ℱ₂ : Set (Submodule F V)} (hsub : ℱ₁ ⊆ ℱ₂) (h₂ : IsIntersectingFamily ℱ₂) :
    IsIntersectingFamily ℱ₁ :=
  fun _ hA _ hB ↦ h₂ (hsub hA) (hsub hB)

/-- A family $\mathcal{F}$ of subspaces of $V$ over a division ring $F$ is a *star subspace family*
if there exists a $1$-dimensional subspace (projective point) $L \le V$ contained in every member of
$\mathcal{F}$. -/
def IsStarSubspaceFamily {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (ℱ : Set (Submodule F V)) : Prop :=
  ∃ L : Submodule F V, Module.finrank F L = 1 ∧ ∀ ⦃A⦄, A ∈ ℱ → L ≤ A

/-- Definitional unfolding of `Submodule.IsStarSubspaceFamily`. -/
theorem isStarSubspaceFamily_def {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (ℱ : Set (Submodule F V)) :
    IsStarSubspaceFamily ℱ =
      (∃ L : Submodule F V, Module.finrank F L = 1 ∧ ∀ ⦃A⦄, A ∈ ℱ → L ≤ A) :=
  rfl

@[simp, grind =]
theorem isStarSubspaceFamily_iff {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {ℱ : Set (Submodule F V)} :
    IsStarSubspaceFamily ℱ ↔
      ∃ L : Submodule F V, Module.finrank F L = 1 ∧ ∀ ⦃A⦄, A ∈ ℱ → L ≤ A :=
  Iff.rfl

/-- Equivalence between `Submodule.IsStarSubspaceFamily` and existence of a common projective point
$p \in \mathbb{P}_F(V)$ (`Projectivization F V`). -/
theorem isStarSubspaceFamily_iff_exists_projectivization {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] {ℱ : Set (Submodule F V)} :
    IsStarSubspaceFamily ℱ ↔
      ∃ p : Projectivization F V, ∀ ⦃A⦄, A ∈ ℱ → p.submodule ≤ A := by
  refine ⟨fun ⟨L, hL, hLA⟩ ↦ ⟨Projectivization.mk'' L hL, fun A hA ↦ ?_⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.submodule, p.finrank_submodule, hp⟩⟩
  rw [Projectivization.submodule_mk'']
  exact hLA hA

/-- Any subfamily of a star subspace family is a star subspace family. -/
theorem IsStarSubspaceFamily.mono {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {ℱ₁ ℱ₂ : Set (Submodule F V)} (hsub : ℱ₁ ⊆ ℱ₂) (h₂ : IsStarSubspaceFamily ℱ₂) :
    IsStarSubspaceFamily ℱ₁ :=
  let ⟨L, hL, hLA⟩ := h₂
  ⟨L, hL, fun _ hA ↦ hLA (hsub hA)⟩

/-- Every star subspace family is an intersecting family. -/
theorem IsStarSubspaceFamily.isIntersectingFamily {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {ℱ : Set (Submodule F V)} (h : IsStarSubspaceFamily ℱ) :
    IsIntersectingFamily ℱ := by
  obtain ⟨L, hL, hLA⟩ := h
  intro A hA B hB hbot
  have hLbot : L = ⊥ := le_bot_iff.mp (hbot ▸ le_inf (hLA hA) (hLA hB))
  rw [hLbot, finrank_bot] at hL
  exact zero_ne_one hL

/-- The canonical $k$-uniform star family of subspaces containing $L$:
$\{A \le V \mid L \le A \text{ and } \dim_F A = k\}$. -/
def starSubspaceSet {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (L : Submodule F V) (k : ℕ) : Set (Submodule F V) :=
  { A : Submodule F V | L ≤ A ∧ Module.finrank F A = k }

/-- Definitional unfolding of `Submodule.starSubspaceSet`. -/
theorem starSubspaceSet_def {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (L : Submodule F V) (k : ℕ) :
    starSubspaceSet L k = { A : Submodule F V | L ≤ A ∧ Module.finrank F A = k } :=
  rfl

@[simp, grind =]
theorem mem_starSubspaceSet_iff {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {L A : Submodule F V} {k : ℕ} :
    A ∈ starSubspaceSet L k ↔ L ≤ A ∧ Module.finrank F A = k :=
  Iff.rfl

/-- Whenever $\dim_F L = 1$, the $k$-uniform star `Submodule.starSubspaceSet L k` is a star
subspace family. -/
theorem isStarSubspaceFamily_starSubspaceSet {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {L : Submodule F V} (hL : Module.finrank F L = 1) (k : ℕ) :
    IsStarSubspaceFamily (starSubspaceSet L k) :=
  ⟨L, hL, fun _ hA ↦ hA.1⟩

/-- Whenever $\dim_F L = 1$, the $k$-uniform star `Submodule.starSubspaceSet L k` is an
intersecting family. -/
theorem isIntersectingFamily_starSubspaceSet {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {L : Submodule F V} (hL : Module.finrank F L = 1) (k : ℕ) :
    IsIntersectingFamily (starSubspaceSet L k) :=
  (isStarSubspaceFamily_starSubspaceSet hL k).isIntersectingFamily

/-- Over a finite division ring $F$ and finite vector space $V$, the number of $k$-dimensional
subspaces containing a $1$-dimensional line $L \le V$ ($k \ge 1$) is
$\binom{\dim_F V - 1}{k - 1}_q$. -/
theorem card_filter_starSubspace {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V]
    [Module F V] [Fintype V] {L : Submodule F V} (hL : Module.finrank F L = 1) {k : ℕ}
    (hk : 1 ≤ k) [DecidablePred fun A : Submodule F V ↦ L ≤ A ∧ Module.finrank F A = k] :
    (Finset.univ.filter (fun A : Submodule F V ↦ L ≤ A ∧ Module.finrank F A = k)).card =
      qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) := by
  classical
  rw [Finset.filter_congr_decidable]
  have hcard := Submodule.card_le_and_le_and_finrank_eq (le_top : L ≤ (⊤ : Submodule F V)) (k - 1)
  rw [finrank_top, hL, show 1 + (k - 1) = k by omega] at hcard
  rw [← hcard]
  congr 1; ext A; simp

/-- `Nat.card` form of the cardinality of `Submodule.starSubspaceSet L k` over a finite division
ring $F$ and finite-dimensional space $V$. -/
theorem natCard_starSubspaceSet {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {L : Submodule F V} (hL : Module.finrank F L = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (starSubspaceSet L k) = qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) := by
  have hcard := Submodule.natCard_le_and_le_and_finrank_eq
    (le_top : L ≤ (⊤ : Submodule F V)) (k - 1)
  rw [finrank_top, hL, show 1 + (k - 1) = k by omega] at hcard
  rw [← hcard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun A ↦ by simp)

/-- The $k$-uniform *hyperplane co-star family* $\{A \le V \mid A \le H \text{ and } \dim_F A = k\}$
inside an ambient subspace $H \le V$. -/
def hyperplaneSubspaceSet {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (H : Submodule F V) (k : ℕ) : Set (Submodule F V) :=
  { A : Submodule F V | A ≤ H ∧ Module.finrank F A = k }

/-- Definitional unfolding of `Submodule.hyperplaneSubspaceSet`. -/
theorem hyperplaneSubspaceSet_def {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (H : Submodule F V) (k : ℕ) :
    hyperplaneSubspaceSet H k = { A : Submodule F V | A ≤ H ∧ Module.finrank F A = k } :=
  rfl

@[simp, grind =]
theorem mem_hyperplaneSubspaceSet_iff {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {H A : Submodule F V} {k : ℕ} :
    A ∈ hyperplaneSubspaceSet H k ↔ A ≤ H ∧ Module.finrank F A = k :=
  Iff.rfl

/-- At the middle dimension ($k \ge 1$, $\dim_F H = 2k - 1$), `hyperplaneSubspaceSet H k` is an
intersecting family. -/
theorem isIntersectingFamily_hyperplaneSubspaceSet {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {H : Submodule F V} {k : ℕ} (hk : 1 ≤ k)
    (hH : Module.finrank F H = 2 * k - 1) :
    IsIntersectingFamily (hyperplaneSubspaceSet H k) := by
  intro A hA B hB hbot
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hsup : Module.finrank F ↥(A ⊔ B) ≤ 2 * k - 1 :=
    hH ▸ Submodule.finrank_mono (sup_le hA.1 hB.1)
  rw [hA.2, hB.2, hbot, finrank_bot, add_zero] at hmod
  omega

/-- At the middle dimension ($k \ge 1$, $\dim_F V = 2k$, $\dim_F H = 2k - 1$), the hyperplane
co-star family has cardinality $\binom{2k - 1}{k}_q = \binom{\dim_F V - 1}{k - 1}_q$, matching the
Erdős–Ko–Rado bound. -/
theorem card_filter_hyperplaneSubspace {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V]
    [Module F V] [Fintype V] {H : Submodule F V} {k : ℕ} (hk : 1 ≤ k)
    (hV : Module.finrank F V = 2 * k) (hH : Module.finrank F H = 2 * k - 1)
    [DecidablePred fun A : Submodule F V ↦ A ≤ H ∧ Module.finrank F A = k] :
    (Finset.univ.filter (fun A : Submodule F V ↦ A ≤ H ∧ Module.finrank F A = k)).card =
      qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) := by
  classical
  rw [Finset.filter_congr_decidable, Submodule.card_le_and_finrank_eq H k, hH, hV,
    ← qBinom_symm (Fintype.card F) (by omega : k ≤ 2 * k - 1)]
  congr 1; omega

/-- For $k \ge 2$ and $\dim_F H = 2k - 1$, `hyperplaneSubspaceSet H k` over a finite division ring
is **not** a star subspace family: no $1$-dimensional line $L \le V$ lies in all $k$-subspaces of
$H$. -/
theorem not_isStarSubspaceFamily_hyperplaneSubspaceSet {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {H : Submodule F V} {k : ℕ}
    (hk2 : 2 ≤ k) (hH : Module.finrank F H = 2 * k - 1) :
    ¬ IsStarSubspaceFamily (hyperplaneSubspaceSet H k) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype V
  rintro ⟨L, hL, hLA⟩
  by_cases hLH : L ≤ H
  · obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (L.comap H.subtype)
    let W' : Submodule F V := W.map H.subtype
    have hW'H : W' ≤ H := Submodule.map_subtype_le H W
    have hL_comap : Module.finrank F ↥(L.comap H.subtype) = 1 := by
      rw [(Submodule.comapSubtypeEquivOfLe hLH).finrank_eq, hL]
    have hdimW : Module.finrank F W = 2 * k - 2 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (L.comap H.subtype) W
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hH,
        hL_comap] at hsup
      omega
    have hdimW' : Module.finrank F W' = 2 * k - 2 := by
      rw [Submodule.finrank_map_subtype_eq, hdimW]
    have hcard_pos : 0 < (Finset.univ.filter
        (fun A : Submodule F V ↦ A ≤ W' ∧ Module.finrank F A = k)).card := by
      rw [Submodule.card_le_and_finrank_eq W' k, hdimW']
      exact Nat.qBinom_pos (Fintype.card F) (by omega : k ≤ 2 * k - 2)
    obtain ⟨A, hA⟩ := Finset.card_pos.mp hcard_pos
    have hAW' : A ≤ W' := (Finset.mem_filter.mp hA).2.1
    have hAk : Module.finrank F A = k := (Finset.mem_filter.mp hA).2.2
    have hLA_mem : L ≤ A := hLA ⟨hAW'.trans hW'H, hAk⟩
    have hL_le_inf : L.comap H.subtype ≤ L.comap H.subtype ⊓ W := by
      refine le_inf le_rfl fun x hx ↦ ?_
      have hxW' : (x : V) ∈ W' := hAW' (hLA_mem hx)
      rcases Submodule.mem_map.mp hxW' with ⟨y, hyW, hyx⟩
      have hxy : y = x := Subtype.ext hyx
      exact hxy ▸ hyW
    rw [hcompl.inf_eq_bot, le_bot_iff] at hL_le_inf
    rw [hL_le_inf, finrank_bot] at hL_comap
    exact zero_ne_one hL_comap
  · have hcard_pos : 0 < (Finset.univ.filter
        (fun A : Submodule F V ↦ A ≤ H ∧ Module.finrank F A = k)).card := by
      rw [Submodule.card_le_and_finrank_eq H k, hH]
      exact Nat.qBinom_pos (Fintype.card F) (by omega : k ≤ 2 * k - 1)
    obtain ⟨A, hA⟩ := Finset.card_pos.mp hcard_pos
    have hAH := (Finset.mem_filter.mp hA).2
    exact hLH ((hLA hAH).trans hAH.1)

end FamilyPredicates

end Submodule

/-! ### 2. Subspace Hoffman bound and harmonic degree-1 reduction -/

namespace GrassmannScheme

section HoffmanBound

private lemma natCast_qBinom (q n r : ℕ) :
    ((qBinom q n r : ℕ) : ℝ) = qBinom (q : ℝ) n r :=
  RingHom.map_qBinom (Nat.castRingHom ℝ) q n r

private lemma pos_qBinom_cast (q : ℕ) {n r : ℕ} (hr : r ≤ n) :
    (0 : ℝ) < qBinom (q : ℝ) n r := by
  rw [← natCast_qBinom]
  exact Nat.cast_pos.mpr (Nat.qBinom_pos q hr)

/-- For an intersecting family $\mathcal{F}$ of subspaces, the quadratic form
$\langle \mathbf{1}_{\mathcal{F}}, \overline{W}_{k, k} \mathbf{1}_{\mathcal{F}} \rangle$
vanishes. -/
theorem disjOp_self_inner_sliceIndicator_eq_zero {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [Fintype V] {ℱ : Finset (Submodule F V)} (k : ℕ)
    (hint : Submodule.IsIntersectingFamily (ℱ : Set (Submodule F V))) :
    @inner ℝ (Space F V k) _ (sliceIndicator ℱ k) (disjOp k k (sliceIndicator ℱ k)) = 0 := by
  classical
  rw [inner_space_eq_sum]
  refine Finset.sum_eq_zero fun A _ ↦ ?_
  rw [sliceIndicator_apply_ite, disjOp_apply_filter]
  by_cases hA : A.submodule ∈ ℱ
  · simp only [hA, ↓reduceIte, one_mul]
    refine Finset.sum_eq_zero fun B hB ↦ ?_
    have hdisj : Disjoint A.submodule B.submodule := (Finset.mem_filter.mp hB).2
    have hBnot : B.submodule ∉ ℱ := fun hBm ↦
      Submodule.isIntersectingFamily_iff_not_disjoint.mp hint hA hBm hdisj
    exact sliceIndicator_apply_of_notMem hBnot
  · simp [hA]

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

/-- Exact Hoffman spectral deficit identity for a $k$-uniform intersecting subspace family
$\mathcal{F}$ ($1 \le k$, $2k \le \dim_F V$) with harmonic decomposition $f$:
\[
  (-\lambda_1) \binom{n}{k}_q |\mathcal{F}| \left(\binom{n - 1}{k - 1}_q - |\mathcal{F}|\right)
  = \binom{n}{k}_q \binom{n - 1}{k - 1}_q
    \sum_{i = 2}^{k} (\lambda_i - \lambda_1) \|f_i\|^2.
\] -/
theorem hoffman_deficit_eq {k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ Module.finrank F V)
    {ℱ : Finset (Submodule F V)} (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : Submodule.IsIntersectingFamily (ℱ : Set (Submodule F V)))
    {f : ℕ → Space F V k} (hf_mem : ∀ i ≤ k, f i ∈ harmonicSubspace k i)
    (hf_sum : sliceIndicator ℱ k = ∑ i ∈ Finset.range (k + 1), f i) :
    let q := Fintype.card F
    let n := Module.finrank F V
    (-kneserEigenvalue q n k 1) * (qBinom q n k : ℝ) * (#ℱ : ℝ) *
        ((qBinom q (n - 1) (k - 1) : ℝ) - (#ℱ : ℝ)) =
      (qBinom q n k : ℝ) * (qBinom q (n - 1) (k - 1) : ℝ) *
        ∑ i ∈ (Finset.range (k + 1)).filter (2 ≤ ·),
          (kneserEigenvalue q n k i - kneserEigenvalue q n k 1) * ‖f i‖ ^ 2 := by
  dsimp only
  set q := Fintype.card F
  set n := Module.finrank F V
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hparseval : (#ℱ : ℝ) = ∑ i ∈ Finset.range (k + 1), ‖f i‖ ^ 2 := by
    rw [← norm_sq_sliceIndicator_eq_card hsz, ← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hf_sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [inner_sum, Finset.sum_eq_single i]
    · exact real_inner_self_eq_norm_sq (f i)
    · intro j hj hji
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact harmonicSubspace_orthogonal hik hjk hji.symm (hf_mem i hik) (hf_mem j hjk)
    · intro h; exact absurd hi h
  have hquad : (0 : ℝ) = ∑ i ∈ Finset.range (k + 1), kneserEigenvalue q n k i * ‖f i‖ ^ 2 := by
    rw [← disjOp_self_inner_sliceIndicator_eq_zero k hint]
    conv_lhs => rw [hf_sum]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [disjOp_self_eq_smul_of_mem_harmonicSubspace hik (hf_mem i hik), real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    · intro j hj hji
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [disjOp_self_eq_smul_of_mem_harmonicSubspace hjk (hf_mem j hjk), real_inner_smul_right,
        harmonicSubspace_orthogonal hik hjk hji.symm (hf_mem i hik) (hf_mem j hjk), mul_zero]
    · intro h; exact absurd hi h
  have hshift :
      ∑ i ∈ Finset.range (k + 1),
          (kneserEigenvalue q n k i - kneserEigenvalue q n k 1) * ‖f i‖ ^ 2 =
        (-kneserEigenvalue q n k 1) * (#ℱ : ℝ) := by
    have hsub :
        ∑ i ∈ Finset.range (k + 1),
          (kneserEigenvalue q n k i - kneserEigenvalue q n k 1) * ‖f i‖ ^ 2 =
        (∑ i ∈ Finset.range (k + 1), kneserEigenvalue q n k i * ‖f i‖ ^ 2) -
          kneserEigenvalue q n k 1 * ∑ i ∈ Finset.range (k + 1), ‖f i‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsub, ← hquad, ← hparseval]; ring
  have hsplit :
      ∑ i ∈ Finset.range (k + 1),
          (kneserEigenvalue q n k i - kneserEigenvalue q n k 1) * ‖f i‖ ^ 2 =
        (kneserEigenvalue q n k 0 - kneserEigenvalue q n k 1) * ‖f 0‖ ^ 2 +
          ∑ i ∈ (Finset.range (k + 1)).filter (2 ≤ ·),
            (kneserEigenvalue q n k i - kneserEigenvalue q n k 1) * ‖f i‖ ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hpart :
        Finset.range (m + 1 + 1) = {0, 1} ∪ (Finset.range (m + 1 + 1)).filter (2 ≤ ·) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_filter]; omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) ((Finset.range (m + 1 + 1)).filter (2 ≤ ·)) := by
      refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
      have h2 := (Finset.mem_filter.mp hi2).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi1
      omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    ring
  have hf0 := norm_sq_harmonic_zero (by omega : k ≤ n) hf_mem hf_sum
  rw [sum_sliceIndicator_eq_card hsz] at hf0
  have hQpos : (0 : ℝ) < (qBinom q n k : ℝ) := pos_qBinom_cast q (by omega : k ≤ n)
  have hf0_mul : ‖f 0‖ ^ 2 * (qBinom q n k : ℝ) = (#ℱ : ℝ) ^ 2 := by
    rw [hf0, div_mul_cancel₀ _ hQpos.ne']
  have hhoff := kneserEigenvalue_zero_sub_one_mul hq hk h2k
  rw [hsplit] at hshift
  calc (-kneserEigenvalue q n k 1) * (qBinom q n k : ℝ) * (#ℱ : ℝ) *
          ((qBinom q (n - 1) (k - 1) : ℝ) - (#ℱ : ℝ))
      = (-kneserEigenvalue q n k 1) * (#ℱ : ℝ) *
          ((qBinom q n k : ℝ) * (qBinom q (n - 1) (k - 1) : ℝ)) -
          ((-kneserEigenvalue q n k 1) * (qBinom q n k : ℝ)) * (#ℱ : ℝ) ^ 2 := by ring
    _ = ((kneserEigenvalue q n k 0 - kneserEigenvalue q n k 1) * ‖f 0‖ ^ 2 +
          ∑ i ∈ (Finset.range (k + 1)).filter (2 ≤ ·),
            (kneserEigenvalue q n k i - kneserEigenvalue q n k 1) * ‖f i‖ ^ 2) *
          ((qBinom q n k : ℝ) * (qBinom q (n - 1) (k - 1) : ℝ)) -
          ((kneserEigenvalue q n k 0 - kneserEigenvalue q n k 1) *
            (qBinom q (n - 1) (k - 1) : ℝ)) *
            (‖f 0‖ ^ 2 * (qBinom q n k : ℝ)) := by
        rw [← hshift, ← hhoff, ← hf0_mul]
    _ = (qBinom q n k : ℝ) * (qBinom q (n - 1) (k - 1) : ℝ) *
          ∑ i ∈ (Finset.range (k + 1)).filter (2 ≤ ·),
            (kneserEigenvalue q n k i - kneserEigenvalue q n k 1) * ‖f i‖ ^ 2 := by ring

/-- **Hsieh's $q$-Erdős–Ko–Rado Upper Bound**: over any finite division ring $F$ of cardinality
$q = |F|$ and finite-dimensional $F$-vector space $V$ with $1 \le k$ and $2k \le \dim_F V$, every
$k$-uniform intersecting family $\mathcal{F}$ of subspaces satisfies
$|\mathcal{F}| \le \binom{\dim_F V - 1}{k - 1}_q$. -/
theorem card_le_qBinom_pred_of_isIntersectingFamily {F' V' : Type*} [DivisionRing F'] [Fintype F']
    [AddCommGroup V'] [Module F' V'] [FiniteDimensional F' V'] {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k ≤ Module.finrank F' V') {ℱ : Finset (Submodule F' V')}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F' A = k)
    (hint : Submodule.IsIntersectingFamily (ℱ : Set (Submodule F' V'))) :
    #ℱ ≤ qBinom (Fintype.card F') (Module.finrank F' V' - 1) (k - 1) := by
  have : Finite V' := Module.finite_of_finite F'
  cases nonempty_fintype V'
  rcases eq_or_ne #ℱ 0 with h0 | hne0
  · omega
  · obtain ⟨f, hf_mem, hf_sum, -⟩ := exists_harmonic_decomp (sliceIndicator ℱ k)
    have hdef := hoffman_deficit_eq hk h2k hsz hint hf_mem hf_sum
    dsimp only at hdef
    set q := Fintype.card F'
    set n := Module.finrank F' V'
    have hq : 2 ≤ q := Fintype.one_lt_card
    have hQ1 : (0 : ℝ) < qBinom (q : ℝ) n k := pos_qBinom_cast q (by omega : k ≤ n)
    have hQ2 : (0 : ℝ) < qBinom (q : ℝ) (n - 1) (k - 1) :=
      pos_qBinom_cast q (by omega : k - 1 ≤ n - 1)
    have hrhs : 0 ≤ qBinom (q : ℝ) n k * qBinom (q : ℝ) (n - 1) (k - 1) *
        ∑ i ∈ (Finset.range (k + 1)).filter (2 ≤ ·),
          (kneserEigenvalue q n k i - kneserEigenvalue q n k 1) * ‖f i‖ ^ 2 := by
      refine mul_nonneg (mul_nonneg hQ1.le hQ2.le) (Finset.sum_nonneg fun i hi ↦ ?_)
      have hi1 := Finset.mem_filter.mp hi
      have hlt := kneserEigenvalue_one_lt_of_two_le hq h2k hi1.2
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1.1))
      exact mul_nonneg (sub_nonneg.mpr hlt.le) (sq_nonneg _)
    rw [← hdef] at hrhs
    have hfac_pos : 0 < (-kneserEigenvalue q n k 1) * qBinom (q : ℝ) n k * (#ℱ : ℝ) := by
      have hneg : 0 < -kneserEigenvalue q n k 1 :=
        neg_pos.mpr (kneserEigenvalue_one_neg (by omega : 1 ≤ q) hk h2k)
      have hF : (0 : ℝ) < (#ℱ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne0)
      exact mul_pos (mul_pos hneg hQ1) hF
    have hsub_nonneg : 0 ≤ qBinom (q : ℝ) (n - 1) (k - 1) - (#ℱ : ℝ) :=
      nonneg_of_mul_nonneg_right hrhs hfac_pos
    rw [← natCast_qBinom] at hsub_nonneg
    exact Nat.cast_le.mp (sub_nonneg.mp hsub_nonneg)

/-- **Spectral Equality Theorem**: if a $k$-uniform intersecting family $\mathcal{F}$ ($1 \le k$,
$2k \le \dim_F V$) attains `#ℱ = qBinom q (n - 1) (k - 1)`, then in any harmonic decomposition
$f$ of `sliceIndicator ℱ k`, every component $f_i$ with $2 \le i \le k$ vanishes. -/
theorem harmonic_eq_zero_of_two_le_of_card_eq {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k ≤ Module.finrank F V) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : Submodule.IsIntersectingFamily (ℱ : Set (Submodule F V)))
    (hcard : #ℱ = qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1))
    {f : ℕ → Space F V k} (hf_mem : ∀ i ≤ k, f i ∈ harmonicSubspace k i)
    (hf_sum : sliceIndicator ℱ k = ∑ i ∈ Finset.range (k + 1), f i)
    {i : ℕ} (hi2 : 2 ≤ i) (hik : i ≤ k) :
    f i = 0 := by
  have hdef := hoffman_deficit_eq hk h2k hsz hint hf_mem hf_sum
  dsimp only at hdef
  set q := Fintype.card F
  set n := Module.finrank F V
  have hcardR : (#ℱ : ℝ) = qBinom (q : ℝ) (n - 1) (k - 1) := by
    rw [hcard, natCast_qBinom]
  rw [hcardR, sub_self, mul_zero] at hdef
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hprod_pos : 0 < qBinom (q : ℝ) n k * qBinom (q : ℝ) (n - 1) (k - 1) :=
    mul_pos (pos_qBinom_cast q (by omega)) (pos_qBinom_cast q (by omega))
  have hsum0 : ∑ j ∈ (Finset.range (k + 1)).filter (2 ≤ ·),
      (kneserEigenvalue q n k j - kneserEigenvalue q n k 1) * ‖f j‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hdef.symm).resolve_left hprod_pos.ne'
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj ↦ by
    have hj1 := Finset.mem_filter.mp hj
    have hlt := kneserEigenvalue_one_lt_of_two_le hq h2k hj1.2
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1.1))
    exact mul_nonneg (sub_nonneg.mpr hlt.le) (sq_nonneg _))).mp hsum0 i
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hik), hi2⟩)
  have hlt := kneserEigenvalue_one_lt_of_two_le hq h2k hi2 hik
  have hsq0 : ‖f i‖ ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_left (sub_pos.mpr hlt).ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Whenever $1 \le k$, $2k \le \dim_F V$, and a $k$-uniform intersecting family $\mathcal{F}$
attains `#ℱ = qBinom q (n - 1) (k - 1)`, its indicator vector lies in the degree-$1$ inclusion
subspace $U_{k, 1}$ (`GrassmannScheme.inclSubspace k 1`). -/
theorem sliceIndicator_mem_inclSubspace_one_of_card_eq {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k ≤ Module.finrank F V) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : Submodule.IsIntersectingFamily (ℱ : Set (Submodule F V)))
    (hcard : #ℱ = qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1)) :
    sliceIndicator ℱ k ∈ inclSubspace k 1 := by
  obtain ⟨f, hf_mem, hf_sum, -⟩ := exists_harmonic_decomp (sliceIndicator ℱ k)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hpart : Finset.range (m + 1 + 1) = {0, 1} ∪ (Finset.range (m + 1 + 1)).filter (2 ≤ ·) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter]; omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) ((Finset.range (m + 1 + 1)).filter (2 ≤ ·)) := by
    refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
    have h2 := (Finset.mem_filter.mp hi2).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi1; omega
  rw [hf_sum, hpart, Finset.sum_union hdisj, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  have htail : ∑ i ∈ (Finset.range (m + 1 + 1)).filter (2 ≤ ·), f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi' := Finset.mem_filter.mp hi
      exact harmonic_eq_zero_of_two_le_of_card_eq hk h2k hsz hint hcard hf_mem hf_sum hi'.2
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi'.1))
  rw [htail, add_zero]
  have hf0 : f 0 ∈ inclSubspace (m + 1) 1 :=
    inclSubspace_mono (Nat.zero_le 1) hk
      (harmonicSubspace_le_inclSubspace _ 0 (hf_mem 0 (by omega)))
  have hf1 : f 1 ∈ inclSubspace (m + 1) 1 :=
    harmonicSubspace_le_inclSubspace _ 1 (hf_mem 1 hk)
  exact Submodule.add_mem _ hf0 hf1

end HoffmanBound

/-! ### 3. Injectivity of $W_{1, k}^{\top}$ and strict star rigidity for $2k < \dim_F V$ -/

section StarRigidity

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V] [Fintype V]

/-- **Injectivity of $W_{1, k}^{\top}$**: whenever $1 \le k$ and $k + 1 \le \dim_F V$, the upward
line-to-$k$-subspace inclusion operator `GrassmannScheme.inclOpAdj 1 k` is injective. -/
theorem inclOpAdj_one_injective {k : ℕ} (hk : 1 ≤ k) (hkm : k + 1 ≤ Module.finrank F V) :
    Function.Injective (inclOpAdj (F := F) (V := V) 1 k) := by
  classical
  cases nonempty_fintype F
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [inclOpAdj_self] at hu; exact hu
  · set q := Fintype.card F
    set m := Module.finrank F V
    have hq : 2 ≤ q := Fintype.one_lt_card
    let e₀ : Space F V k := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have hsum_zero : ∑ L : Grassmannian F 1 V, u L = 0 := by
      have hin0 : @inner ℝ (Space F V 1) _ (inclOp 1 k e₀) u = 0 := by
        rw [inclOp_inner_eq, hu, inner_zero_right]
      rw [inner_space_eq_sum] at hin0
      have hconst (L : Grassmannian F 1 V) :
          inclOp 1 k e₀ L = (qBinom q (m - 1) (k - 1) : ℝ) := by
        rw [inclOp_apply_filter]
        have h1 : ∑ A ∈ Finset.univ.filter (fun A : Grassmannian F k V ↦ L.submodule ≤ A.submodule),
            e₀ A = ((Finset.univ.filter
              (fun A : Grassmannian F k V ↦ L.submodule ≤ A.submodule)).card : ℝ) := by
          simp [e₀]
        rw [h1]
        have hcard := Submodule.card_le_and_le_and_finrank_eq
          (le_top : L.submodule ≤ (⊤ : Submodule F V)) (k - 1)
        rw [finrank_top, L.finrank_submodule, show 1 + (k - 1) = k by omega] at hcard
        rw [← natCast_qBinom, ← hcard]; norm_cast
        exact Finset.card_bij (fun A _ ↦ A.submodule)
          (fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2,
            le_top, A.finrank_submodule⟩)
          (fun _ _ _ _ h ↦ Grassmannian.ext h)
          (fun b hb ↦ ⟨⟨b, ⟨Module.Finite.of_finite, (Finset.mem_filter.mp hb).2.2.2⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩, rfl⟩)
      simp_rw [hconst, ← Finset.mul_sum] at hin0
      exact (mul_eq_zero.mp hin0).resolve_left (pos_qBinom_cast q (by omega : k - 1 ≤ m - 1)).ne'
    ext L₁; simp only [PiLp.zero_apply]
    have heval : inclOp 1 k (inclOpAdj 1 k u) L₁ = 0 := by rw [hu, map_zero]; rfl
    rw [inclOp_apply_filter] at heval
    have hswap :
        ∑ B ∈ Finset.univ.filter (fun B : Grassmannian F k V ↦ L₁.submodule ≤ B.submodule),
          inclOpAdj 1 k u B =
        ∑ L₂ : Grassmannian F 1 V,
          ((Finset.univ.filter
            (fun B : Grassmannian F k V ↦
              L₁.submodule ≤ B.submodule ∧ L₂.submodule ≤ B.submodule)).card :
            ℝ) * u L₂ := by
      simp_rw [inclOpAdj_apply_filter, Finset.sum_filter]
      have h1 (B : Grassmannian F k V) :
          (if L₁.submodule ≤ B.submodule then
            ∑ L₂ : Grassmannian F 1 V, if L₂.submodule ≤ B.submodule then u L₂ else 0 else 0) =
          ∑ L₂ : Grassmannian F 1 V,
            if L₁.submodule ≤ B.submodule ∧ L₂.submodule ≤ B.submodule then u L₂ else 0 := by
        by_cases hLB : L₁.submodule ≤ B.submodule <;> simp [hLB]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L₂ _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hpair_card (L₂ : Grassmannian F 1 V) :
        ((Finset.univ.filter
          (fun B : Grassmannian F k V ↦
            L₁.submodule ≤ B.submodule ∧ L₂.submodule ≤ B.submodule)).card :
          ℝ) =
        if L₂ = L₁ then (qBinom q (m - 1) (k - 1) : ℝ) else (qBinom q (m - 2) (k - 2) : ℝ) := by
      by_cases hL : L₂ = L₁
      · subst hL; simp only [↓reduceIte]
        have hcard := Submodule.card_le_and_le_and_finrank_eq
          (le_top : L₂.submodule ≤ (⊤ : Submodule F V)) (k - 1)
        rw [finrank_top, L₂.finrank_submodule, show 1 + (k - 1) = k by omega] at hcard
        rw [← natCast_qBinom, ← hcard]; norm_cast
        exact Finset.card_bij (fun B _ ↦ B.submodule)
          (fun B hB ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2.1,
            le_top, B.finrank_submodule⟩)
          (fun _ _ _ _ h ↦ Grassmannian.ext h)
          (fun b hb ↦ ⟨⟨b, ⟨Module.Finite.of_finite, (Finset.mem_filter.mp hb).2.2.2⟩⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1, (Finset.mem_filter.mp hb).2.1⟩,
            rfl⟩)
      · simp only [hL, ↓reduceIte]
        have hnot_le : ¬ L₁.submodule ≤ L₂.submodule := fun hle ↦
          hL (Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle
            (L₁.finrank_submodule.trans L₂.finrank_submodule.symm))).symm
        have hinf_lt : L₁.submodule ⊓ L₂.submodule < L₁.submodule :=
          lt_of_le_of_ne inf_le_left fun heq ↦ hnot_le (heq ▸ inf_le_right)
        have hinf_dim : Module.finrank F ↥(L₁.submodule ⊓ L₂.submodule) = 0 := by
          have hlt := Submodule.finrank_lt_finrank_of_lt hinf_lt
          rw [L₁.finrank_submodule] at hlt; omega
        have hsup_dim : Module.finrank F ↥(L₁.submodule ⊔ L₂.submodule) = 2 := by
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq L₁.submodule L₂.submodule
          rw [L₁.finrank_submodule, L₂.finrank_submodule, hinf_dim, add_zero] at hmod; exact hmod
        have hcard := Submodule.card_le_and_le_and_finrank_eq
          (le_top : L₁.submodule ⊔ L₂.submodule ≤ (⊤ : Submodule F V)) (k - 2)
        rw [finrank_top, hsup_dim, show 2 + (k - 2) = k by omega] at hcard
        rw [← natCast_qBinom, ← hcard]; norm_cast
        exact Finset.card_bij (fun B _ ↦ B.submodule)
          (fun B hB ↦ by
            have h := (Finset.mem_filter.mp hB).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sup_le h.1 h.2, le_top,
              B.finrank_submodule⟩)
          (fun _ _ _ _ h ↦ Grassmannian.ext h)
          (fun b hb ↦ by
            have h := (Finset.mem_filter.mp hb).2
            exact ⟨⟨b, ⟨Module.Finite.of_finite, h.2.2⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              le_sup_left.trans h.1, le_sup_right.trans h.1⟩, rfl⟩)
    rw [hswap] at heval
    simp_rw [hpair_card] at heval
    have hsplit :
        (∑ L₂ : Grassmannian F 1 V,
          (if L₂ = L₁ then (qBinom q (m - 1) (k - 1) : ℝ)
            else (qBinom q (m - 2) (k - 2) : ℝ)) * u L₂) =
        ((qBinom q (m - 1) (k - 1) : ℝ) - (qBinom q (m - 2) (k - 2) : ℝ)) * u L₁ +
          (qBinom q (m - 2) (k - 2) : ℝ) * ∑ L₂ : Grassmannian F 1 V, u L₂ := by
      have hterm (L₂ : Grassmannian F 1 V) :
          (if L₂ = L₁ then (qBinom q (m - 1) (k - 1) : ℝ)
            else (qBinom q (m - 2) (k - 2) : ℝ)) * u L₂ =
          (if L₂ = L₁ then ((qBinom q (m - 1) (k - 1) : ℝ) - (qBinom q (m - 2) (k - 2) : ℝ)) * u L₁
            else 0) + (qBinom q (m - 2) (k - 2) : ℝ) * u L₂ := by
        by_cases h : L₂ = L₁
        · simp [h]; ring
        · simp [h]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ L₁),
        ← Finset.mul_sum]
    rw [hsplit, hsum_zero, mul_zero, add_zero] at heval
    have hpascal :
        qBinom q (m - 1) (k - 1) =
          q ^ (k - 1) * qBinom q (m - 2) (k - 1) + qBinom q (m - 2) (k - 2) := by
      simpa [show m - 2 + 1 = m - 1 by omega, show k - 2 + 1 = k - 1 by omega] using
        qBinom_succ_succ q (m - 2) (k - 2)
    have hdiff_pos : 0 < (qBinom q (m - 1) (k - 1) : ℝ) - (qBinom q (m - 2) (k - 2) : ℝ) := by
      have hpos_nat : 0 < q ^ (k - 1) * qBinom q (m - 2) (k - 1) :=
        Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
          (Nat.qBinom_pos q (by omega : k - 1 ≤ m - 2))
      have hcast : qBinom (q : ℝ) (m - 1) (k - 1) =
          ((q ^ (k - 1) * qBinom q (m - 2) (k - 1) : ℕ) : ℝ) + qBinom (q : ℝ) (m - 2) (k - 2) := by
        rw [← natCast_qBinom, ← natCast_qBinom, hpascal, Nat.cast_add]
      rw [hcast, add_sub_cancel_right]
      exact Nat.cast_pos.mpr hpos_nat
    exact (mul_eq_zero.mp heval).resolve_left hdiff_pos.ne'

private lemma exists_complement_containing_line {F' V' : Type*} [DivisionRing F']
    [AddCommGroup V'] [Module F' V'] [FiniteDimensional F' V'] {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k < Module.finrank F' V') {A : Submodule F' V'} (hAk : Module.finrank F' A = k)
    (L : Grassmannian F' 1 V') (hnot : ¬ L.submodule ≤ A) :
    ∃ C : Submodule F' V',
      L.submodule ≤ C ∧ Disjoint A C ∧ Module.finrank F' C = Module.finrank F' V' - k := by
  have hLA_disj : Disjoint L.submodule A := by
    rw [disjoint_iff]
    by_contra hne
    have hlt : L.submodule ⊓ A < L.submodule :=
      lt_of_le_of_ne inf_le_left fun heq ↦ hnot (heq ▸ inf_le_right)
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    rw [L.finrank_submodule] at hdim
    exact hne (Submodule.finrank_eq_zero.mp (by omega))
  let π := L.submodule.mkQ
  have hsurj : Function.Surjective π := L.submodule.mkQ_surjective
  have hker : LinearMap.ker π = L.submodule := L.submodule.ker_mkQ
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (A.map π)
  refine ⟨W.comap π, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]
    exact W.zero_mem
  · rw [disjoint_iff, eq_bot_iff]
    intro x ⟨hxA, hxC⟩
    have hπx : π x ∈ A.map π ⊓ W := ⟨Submodule.mem_map_of_mem hxA, hxC⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hπx
    have hxL : x ∈ L.submodule := hker ▸ LinearMap.mem_ker.mpr hπx
    have hx0 : x ∈ L.submodule ⊓ A := ⟨hxL, hxA⟩
    rwa [disjoint_iff.mp hLA_disj] at hx0
  · have hdimQ : Module.finrank F' (V' ⧸ L.submodule) = Module.finrank F' V' - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker π
      rw [L.submodule.range_mkQ, finrank_top, hker, L.finrank_submodule] at hrn; omega
    have hdimAπ : Module.finrank F' ↥(A.map π) = k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (π.comp A.subtype)
      have hrange : LinearMap.range (π.comp A.subtype) = A.map π := by
        rw [LinearMap.range_comp, Submodule.range_subtype]
      have hkerA : LinearMap.ker (π.comp A.subtype) = ⊥ := by
        ext x; simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.mem_bot]
        refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
        have hxL : (x : V') ∈ L.submodule := hker ▸ LinearMap.mem_ker.mpr hx
        have hx0 : (x : V') ∈ L.submodule ⊓ A := ⟨hxL, x.property⟩
        rw [disjoint_iff.mp hLA_disj] at hx0
        exact Subtype.ext ((Submodule.mem_bot F').mp hx0)
      rw [hrange, hkerA, finrank_bot, add_zero, hAk] at hrn; exact hrn
    have hdimW : Module.finrank F' W = Module.finrank F' V' - 1 - k := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (A.map π) W
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimQ,
        hdimAπ] at hsup
      omega
    have hLC : L.submodule ≤ W.comap π := fun x hx ↦ by
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]
      exact W.zero_mem
    have hrnC := LinearMap.finrank_range_add_finrank_ker (π.comp (W.comap π).subtype)
    have hrangeC : LinearMap.range (π.comp (W.comap π).subtype) = W := by
      rw [LinearMap.range_comp, Submodule.range_subtype,
        Submodule.map_comap_eq_of_surjective hsurj W]
    have hkerC : LinearMap.ker (π.comp (W.comap π).subtype) =
        L.submodule.comap (W.comap π).subtype := by
      ext x; simp [LinearMap.mem_ker, ← hker]
    rw [hrangeC, hkerC, (Submodule.comapSubtypeEquivOfLe hLC).finrank_eq, L.finrank_submodule,
      hdimW] at hrnC
    omega

end StarRigidity

end GrassmannScheme

namespace Submodule

section EqualityRigidity

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]

/-- **Strict Star Rigidity (`2k < dim_F V`)**: if $1 \le k$, $2k < \dim_F V$, and a $k$-uniform
intersecting family $\mathcal{F}$ attains $|\mathcal{F}| = \binom{\dim_F V - 1}{k - 1}_q$, then
$\mathcal{F}$ is a star subspace family. -/
theorem isStarSubspaceFamily_of_card_eq_qBinom_pred [FiniteDimensional F V] {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k < Module.finrank F V) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : IsIntersectingFamily (ℱ : Set (Submodule F V)))
    (hcard : #ℱ = qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1)) :
    IsStarSubspaceFamily (ℱ : Set (Submodule F V)) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  have hmem1 :=
    GrassmannScheme.sliceIndicator_mem_inclSubspace_one_of_card_eq hk h2k.le hsz hint hcard
  obtain ⟨w, hw⟩ := GrassmannScheme.mem_inclSubspace_one_iff.mp hmem1
  have hw_out_zero {A : Submodule F V} (hA : A ∈ ℱ) (L : Grassmannian F 1 V)
      (hnot : ¬ L.submodule ≤ A) : w L = 0 := by
    obtain ⟨C, hLC, hAC_disj, hdimC⟩ :=
      GrassmannScheme.exists_complement_containing_line hk h2k (hsz hA) L hnot
    let liftSlice (j : ℕ) (M : Grassmannian F j C) : Grassmannian F j V :=
      M.map C.subtype C.injective_subtype
    let u : GrassmannScheme.Space F C 1 := WithLp.toLp 2 fun M ↦ w (liftSlice 1 M)
    have hu_ker : GrassmannScheme.inclOpAdj (F := F) (V := C) 1 k u = 0 := by
      ext B'; simp only [PiLp.zero_apply]
      rw [GrassmannScheme.inclOpAdj_apply_filter]
      have hB_disj : Disjoint A (liftSlice k B').submodule :=
        hAC_disj.mono_right (Submodule.map_subtype_le C B'.submodule)
      have hB_notMem : (liftSlice k B').submodule ∉ ℱ := fun hBm ↦
        isIntersectingFamily_iff_not_disjoint.mp hint hA hBm hB_disj
      have h0 : GrassmannScheme.sliceIndicator ℱ k (liftSlice k B') = 0 :=
        GrassmannScheme.sliceIndicator_apply_of_notMem hB_notMem
      rw [hw (liftSlice k B')] at h0
      rw [← h0]
      refine Finset.sum_bij (fun M _ ↦ liftSlice 1 M) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro M hM
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Submodule.map_mono (Finset.mem_filter.mp hM).2⟩
      · intro M₁ _ M₂ _ hEq
        exact Grassmannian.map_injective C.subtype C.injective_subtype hEq
      · intro N hN
        have hNB : N.submodule ≤ B'.submodule.map C.subtype := (Finset.mem_filter.mp hN).2
        have hNC : N.submodule ≤ C := hNB.trans (Submodule.map_subtype_le C B'.submodule)
        let M : Grassmannian F 1 C :=
          ⟨N.submodule.comap C.subtype, inferInstance,
            (Submodule.comapSubtypeEquivOfLe hNC).finrank_eq.trans N.finrank_submodule⟩
        have hmapM : M.submodule.map C.subtype = N.submodule := by
          change (N.submodule.comap C.subtype).map C.subtype = N.submodule
          rw [Submodule.map_comap_eq, C.range_subtype, inf_eq_right.mpr hNC]
        have hMB' : M.submodule ≤ B'.submodule := fun x hx ↦ by
          have hxN : (x : V) ∈ N.submodule := hx
          rcases Submodule.mem_map.mp (hNB hxN) with ⟨y, hyB', hyx⟩
          exact Subtype.ext hyx ▸ hyB'
        exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMB'⟩, Grassmannian.ext hmapM⟩
    have hu0 : u = 0 :=
      GrassmannScheme.inclOpAdj_one_injective hk (by omega : k + 1 ≤ Module.finrank F C)
        (hu_ker.trans (map_zero _).symm)
    let L_C : Grassmannian F 1 C :=
      ⟨L.submodule.comap C.subtype, inferInstance,
        (Submodule.comapSubtypeEquivOfLe hLC).finrank_eq.trans L.finrank_submodule⟩
    have hlift_L : liftSlice 1 L_C = L := by
      apply Grassmannian.ext
      change (L.submodule.comap C.subtype).map C.subtype = L.submodule
      rw [Submodule.map_comap_eq, C.range_subtype, inf_eq_right.mpr hLC]
    have heval : u L_C = 0 := by rw [hu0]; rfl
    change w (liftSlice 1 L_C) = 0 at heval
    rwa [hlift_L] at heval
  have hpos : 0 < #ℱ := by
    rw [hcard]; exact Nat.qBinom_pos (Fintype.card F) (by omega)
  obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp hpos
  let A₀_slice : Grassmannian F k V := ⟨A₀, inferInstance, hsz hA₀⟩
  have hsum_A₀ :
      ∑ L ∈ Finset.univ.filter (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A₀), w L = 1 := by
    have h1 := hw A₀_slice
    rw [GrassmannScheme.sliceIndicator_apply_of_mem hA₀] at h1
    exact h1.symm
  obtain ⟨L₀, _, hw_ne⟩ :
      ∃ L₀ ∈ Finset.univ.filter (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A₀), w L₀ ≠ 0 := by
    by_contra! hall0
    rw [Finset.sum_eq_zero hall0] at hsum_A₀
    norm_num at hsum_A₀
  refine ⟨L₀.submodule, L₀.finrank_submodule, fun A hA ↦ ?_⟩
  by_contra hnot
  exact hw_ne (hw_out_zero hA L₀ hnot)

/-- **Complete Equality Classification (`2k < dim_F V`)**: for $1 \le k$ and $2k < \dim_F V$, a
$k$-uniform intersecting family `ℱ : Finset (Submodule F V)` has cardinality
$\binom{\dim_F V - 1}{k - 1}_q$ if and only if there exists a $1$-dimensional subspace $L \le V$
such that `ℱ` consists of all $k$-dimensional subspaces containing $L$. -/
theorem card_eq_qBinom_pred_iff_exists_line [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k < Module.finrank F V) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : IsIntersectingFamily (ℱ : Set (Submodule F V)))
    [∀ L : Submodule F V, DecidablePred fun A : Submodule F V ↦ L ≤ A ∧ Module.finrank F A = k] :
    #ℱ = qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) ↔
      ∃ L : Submodule F V, Module.finrank F L = 1 ∧
        ℱ = Finset.univ.filter (fun A : Submodule F V ↦ L ≤ A ∧ Module.finrank F A = k) := by
  refine ⟨fun hcard ↦ ?_, fun ⟨L, hL, hEq⟩ ↦ hEq ▸ card_filter_starSubspace hL hk⟩
  obtain ⟨L, hL, hLA⟩ := isStarSubspaceFamily_of_card_eq_qBinom_pred hk h2k hsz hint hcard
  refine ⟨L, hL, Finset.eq_of_subset_of_card_le (fun A hA ↦ ?_) ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLA hA, hsz hA⟩
  · rw [card_filter_starSubspace hL hk, hcard]

end EqualityRigidity

section NatCardBridges

/-- `Nat.card` form of Hsieh's $q$-Erdős–Ko–Rado theorem over any `[DivisionRing F] [Finite F]`
and `[FiniteDimensional F V]`. -/
theorem natCard_le_qBinom_pred_of_isIntersectingFamily {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k ≤ Module.finrank F V) {ℱ : Set (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k) (hint : IsIntersectingFamily ℱ) :
    Nat.card ℱ ≤ qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype V
  let ℱ' : Finset (Submodule F V) := ℱ.toFinset
  have hsz' : ∀ ⦃A⦄, A ∈ ℱ' → Module.finrank F A = k := fun A hA ↦ hsz (Set.mem_toFinset.mp hA)
  have hint' : IsIntersectingFamily (ℱ' : Set (Submodule F V)) := by
    rwa [Set.coe_toFinset]
  have hle := GrassmannScheme.card_le_qBinom_pred_of_isIntersectingFamily hk h2k hsz' hint'
  rwa [← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card] at hle

/-- `Nat.card` form of strict star equality rigidity (`2k < dim_F V`) over any
`[DivisionRing F] [Finite F]` and `[FiniteDimensional F V]`. -/
theorem natCard_eq_qBinom_pred_iff_exists_starSubspaceSet {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k < Module.finrank F V) {ℱ : Set (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k) (hint : IsIntersectingFamily ℱ) :
    Nat.card ℱ = qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) ↔
      ∃ L : Submodule F V, Module.finrank F L = 1 ∧ ℱ = starSubspaceSet L k := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype V
  refine ⟨fun hcard ↦ ?_, fun ⟨L, hL, hEq⟩ ↦ hEq ▸ natCard_starSubspaceSet hL hk⟩
  let ℱ' : Finset (Submodule F V) := ℱ.toFinset
  have hsz' : ∀ ⦃A⦄, A ∈ ℱ' → Module.finrank F A = k := fun A hA ↦ hsz (Set.mem_toFinset.mp hA)
  have hint' : IsIntersectingFamily (ℱ' : Set (Submodule F V)) := by rwa [Set.coe_toFinset]
  have hcard' : #ℱ' = qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) := by
    rw [← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card, hcard]
  obtain ⟨L, hL, hEq'⟩ := (card_eq_qBinom_pred_iff_exists_line hk h2k hsz' hint').mp hcard'
  refine ⟨L, hL, ?_⟩
  ext A
  have hiff := Finset.ext_iff.mp hEq' A
  simpa [ℱ', starSubspaceSet_def] using hiff

end NatCardBridges

end Submodule

/-! ### 4. Grassmannian and `TauCeti.finiteGrassmannian` corollaries -/

/-- Hsieh's $q$-Erdős–Ko–Rado bound formulated directly on `Finset (Grassmannian F k V)`. -/
theorem GrassmannScheme.card_grassmannian_intersecting_le {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k ≤ Module.finrank F V) (𝒢 : Finset (Grassmannian F k V))
    (hint : ∀ ⦃A⦄, A ∈ 𝒢 → ∀ ⦃B⦄, B ∈ 𝒢 → A.submodule ⊓ B.submodule ≠ ⊥) :
    #𝒢 ≤ qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) := by
  classical
  let ℱ : Finset (Submodule F V) := 𝒢.image Grassmannian.submodule
  have hcard : #𝒢 = #ℱ :=
    (Finset.card_image_of_injective 𝒢 Grassmannian.submodule_injective).symm
  have hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k := by
    intro A hA; rcases Finset.mem_image.mp hA with ⟨S, _, rfl⟩; exact S.finrank_submodule
  have hint' : Submodule.IsIntersectingFamily (ℱ : Set (Submodule F V)) := by
    intro A hA B hB
    rcases Finset.mem_image.mp hA with ⟨S, hS, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨T, hT, rfl⟩
    exact hint hS hT
  rw [hcard]
  exact GrassmannScheme.card_le_qBinom_pred_of_isIntersectingFamily hk h2k hsz hint'

/-- Hsieh's $q$-Erdős–Ko–Rado bound on `TauCeti.finiteGrassmannian 𝕜 k N` over a finite field
$\mathbb{k}$ ($1 \le k$, $2k \le N$). -/
theorem GrassmannScheme.card_finiteGrassmannian_intersecting_le {𝕜 : Type*} [Field 𝕜] [Fintype 𝕜]
    {k N : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ N) (𝒢 : Finset (TauCeti.finiteGrassmannian 𝕜 k N))
    (hint : ∀ ⦃A⦄, A ∈ 𝒢 → ∀ ⦃B⦄, B ∈ 𝒢 → A.val ⊓ B.val ≠ ⊥) :
    #𝒢 ≤ qBinom (Fintype.card 𝕜) (N - 1) (k - 1) := by
  classical
  let e := (Grassmannian.equivFiniteGrassmannian 𝕜 k N).symm
  let 𝒢' : Finset (Grassmannian 𝕜 k (Fin N → 𝕜)) := 𝒢.image e
  have hcard : #𝒢 = #𝒢' := (Finset.card_image_of_injective 𝒢 e.injective).symm
  have hint' : ∀ ⦃A⦄, A ∈ 𝒢' → ∀ ⦃B⦄, B ∈ 𝒢' → A.submodule ⊓ B.submodule ≠ ⊥ := by
    intro A hA B hB
    rcases Finset.mem_image.mp hA with ⟨A₀, hA₀, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
    exact hint hA₀ hB₀
  have hfin : Module.finrank 𝕜 (Fin N → 𝕜) = N := Module.finrank_fin_fun 𝕜
  have hle :=
    GrassmannScheme.card_grassmannian_intersecting_le hk (by rw [hfin]; exact h2k) 𝒢' hint'
  rwa [hfin, ← hcard] at hle

/-! ### 5. Non-vacuity and middle-dimension sharpness witnesses -/

namespace Submodule

section Witnesses

/-- Concrete `[Nontrivial]` witnesses on $2$-planes in $\mathbb{F}_2^4$ ($q = 2, n = 4, k = 2$):
1. A star family of size $\binom{3}{1}_2 = 7$ satisfying `IsStarSubspaceFamily` and
   `IsIntersectingFamily`.
2. A hyperplane co-star family of size $\binom{3}{2}_2 = 7$ satisfying `IsIntersectingFamily` and
   `¬ IsStarSubspaceFamily` (certifying sharpness of $2k < n$ for star uniqueness).
3. The full $2$-plane Grassmannian of size $\binom{4}{2}_2 = 35$, satisfying
   `¬ IsIntersectingFamily`. -/
theorem exists_hyperplane_extremal_non_star_zmod_two_fin_four :
    Nontrivial (Fin 4 → ZMod 2) ∧
      (∃ 𝒮 : Finset (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
        (∀ A ∈ 𝒮, Module.finrank (ZMod 2) A = 2) ∧
        IsStarSubspaceFamily (𝒮 : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) ∧
        #𝒮 = 7) ∧
      (∃ ℋ : Finset (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
        (∀ A ∈ ℋ, Module.finrank (ZMod 2) A = 2) ∧
        IsIntersectingFamily (ℋ : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) ∧
        ¬ IsStarSubspaceFamily (ℋ : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) ∧
        #ℋ = 7) ∧
      (∃ 𝒰 : Finset (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
        (∀ A ∈ 𝒰, Module.finrank (ZMod 2) A = 2) ∧
        ¬ IsIntersectingFamily (𝒰 : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)))) := by
  classical
  have hfin4 : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := Module.finrank_fin_fun (ZMod 2)
  have hcardL : (Finset.univ.filter
      (fun L : Submodule (ZMod 2) (Fin 4 → ZMod 2) ↦ Module.finrank (ZMod 2) L = 1)).card > 0 := by
    rw [Submodule.card_finrank_eq, hfin4, ZMod.card 2]
    exact Nat.qBinom_pos 2 (by decide)
  obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp hcardL
  have hL₀_dim : Module.finrank (ZMod 2) L₀ = 1 := (Finset.mem_filter.mp hL₀).2
  have hcardH : (Finset.univ.filter
      (fun H : Submodule (ZMod 2) (Fin 4 → ZMod 2) ↦ Module.finrank (ZMod 2) H = 3)).card > 0 := by
    rw [Submodule.card_finrank_eq, hfin4, ZMod.card 2]
    exact Nat.qBinom_pos 2 (by decide)
  obtain ⟨H₀, hH₀⟩ := Finset.card_pos.mp hcardH
  have hH₀_dim : Module.finrank (ZMod 2) H₀ = 3 := (Finset.mem_filter.mp hH₀).2
  let 𝒮 := Finset.univ.filter
    (fun A : Submodule (ZMod 2) (Fin 4 → ZMod 2) ↦ L₀ ≤ A ∧ Module.finrank (ZMod 2) A = 2)
  let ℋ := Finset.univ.filter
    (fun A : Submodule (ZMod 2) (Fin 4 → ZMod 2) ↦ A ≤ H₀ ∧ Module.finrank (ZMod 2) A = 2)
  let 𝒰 := Finset.univ.filter
    (fun A : Submodule (ZMod 2) (Fin 4 → ZMod 2) ↦ Module.finrank (ZMod 2) A = 2)
  have hcoe𝒮 : (𝒮 : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) = starSubspaceSet L₀ 2 := by
    ext A; simp [𝒮, starSubspaceSet_def]
  have hcoeℋ : (ℋ : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) = hyperplaneSubspaceSet H₀ 2 := by
    ext A; simp [ℋ, hyperplaneSubspaceSet_def]
  refine ⟨inferInstance,
    ⟨𝒮, fun A hA ↦ (Finset.mem_filter.mp hA).2.2,
      hcoe𝒮 ▸ isStarSubspaceFamily_starSubspaceSet hL₀_dim 2, ?_⟩,
    ⟨ℋ, fun A hA ↦ (Finset.mem_filter.mp hA).2.2,
      hcoeℋ ▸ isIntersectingFamily_hyperplaneSubspaceSet (by decide) hH₀_dim,
      hcoeℋ ▸ not_isStarSubspaceFamily_hyperplaneSubspaceSet (by decide) hH₀_dim, ?_⟩,
    ⟨𝒰, fun A hA ↦ (Finset.mem_filter.mp hA).2, fun hint𝒰 ↦ ?_⟩⟩
  · rw [card_filter_starSubspace hL₀_dim (by decide), hfin4, ZMod.card 2]
    exact qBinom_two_three_one
  · rw [card_filter_hyperplaneSubspace (by decide) hfin4 hH₀_dim, hfin4, ZMod.card 2]
    exact qBinom_two_three_one
  · have hle := GrassmannScheme.card_le_qBinom_pred_of_isIntersectingFamily (k := 2) (by decide)
      (by rw [hfin4]) (fun A hA ↦ (Finset.mem_filter.mp hA).2) hint𝒰
    rw [Submodule.card_finrank_eq, hfin4, ZMod.card 2, qBinom_two_three_one] at hle
    have h35 : qBinom 2 4 2 = 35 := by
      have h32 : qBinom 2 3 2 = 7 := by
        rw [← qBinom_symm 2 (by decide : 2 ≤ 3)]; exact qBinom_two_three_one
      rw [show (4 : ℕ) = 3 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl, qBinom_succ_succ,
        h32, qBinom_two_three_one]
      norm_num
    omega

/-- Concrete `[Nontrivial]` strict star rigidity witness on $2$-planes in $\mathbb{F}_2^5$
($q = 2, n = 5, k = 2$, $2k = 4 < 5$): every intersecting $2$-plane family has size at most
$\binom{4}{1}_2 = 15$, and equality characterizes star families uniquely. -/
theorem exists_star_rigidity_witness_zmod_two_fin_five :
    Nontrivial (Fin 5 → ZMod 2) ∧
      qBinom 2 (5 - 1) (2 - 1) = 15 ∧
      (∀ ℱ : Finset (Submodule (ZMod 2) (Fin 5 → ZMod 2)),
        (∀ A ∈ ℱ, Module.finrank (ZMod 2) A = 2) →
        IsIntersectingFamily (ℱ : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))) →
        #ℱ = 15 →
        IsStarSubspaceFamily (ℱ : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)))) := by
  have hfin5 : Module.finrank (ZMod 2) (Fin 5 → ZMod 2) = 5 := Module.finrank_fin_fun (ZMod 2)
  have h15 : qBinom 2 4 1 = 15 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl, qBinom_succ_succ,
      qBinom_two_three_one, qBinom_zero_right]
    norm_num
  refine ⟨inferInstance, h15, fun ℱ hsz hint hcard ↦ ?_⟩
  refine isStarSubspaceFamily_of_card_eq_qBinom_pred (k := 2) (by decide) (by rw [hfin5]; decide)
    hsz hint ?_
  rw [hfin5, ZMod.card 2, show 5 - 1 = 4 from rfl, show 2 - 1 = 1 from rfl, h15, hcard]

end Witnesses

end Submodule
end
