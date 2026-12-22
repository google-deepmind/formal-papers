module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Algebra.Field.ZMod

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Gaussian-Binomial Cardinality and Incidence Enumeration on Finite Grassmannians

Over a finite division ring or finite field $K$ of cardinality $q = \mathrm{Nat.card}\,K$, this
module establishes finiteness and exact Gaussian-binomial cardinality formulas for the subspace
Grassmannian $\mathrm{Gr}_K(k, V)$, subspace and quotient containment fibers, two-step nested
Grassmannian flags, vanishing and non-vanishing linear functionals and dual pairs on
$\mathrm{Module.Dual}\,K\,V$, and projective subspaces and hyperplanes of $\mathbb{P}_K(V)$ subject
to point-incidence constraints, under standard Lean axioms.

## Main declarations

- **Finiteness, submodule equivalence, and Gaussian-binomial cardinality** (`Grassmannian`):
  `Grassmannian.instFinite`, `Grassmannian.instFiniteOfFiniteDimensional`,
  `Grassmannian.isEmpty_of_finrank_lt`, `Grassmannian.nonempty_iff`,
  `Grassmannian.equivSubmoduleFinrankEq`, `Grassmannian.natCard_eq_qBinom`,
  `Grassmannian.card_eq_qBinom`, `Grassmannian.natCard_succ_mul_pow_sub_one`,
  `Grassmannian.natCard_sub_finrank`.
- **Containment fibers and nested flag enumeration** (`Grassmannian`):
  `Grassmannian.subtypeLeEquiv`, `Grassmannian.quotientGeEquiv`,
  `Grassmannian.natCard_le_submodule`, `Grassmannian.natCard_submodule_le`,
  `Grassmannian.natCard_flag_le`, `Grassmannian.natCard_flag_le_swap`,
  `Grassmannian.natCard_flag_le_eq_mul_sub`.
- **Linear-functional and dual-pair non-vanishing counts** (`Grassmannian`):
  `Grassmannian.finrank_inf_ker_of_not_le`, `Grassmannian.natCard_dual_ker_ge`,
  `Grassmannian.natCard_dual_forall_eq_zero`, `Grassmannian.natCard_dual_not_ker_ge`,
  `Grassmannian.natCard_dual_not_forall_eq_zero`, `Grassmannian.natCard_dual_pair_not_ker_ge`,
  `Grassmannian.natCard_dual_ker_ge_submodule`, `Grassmannian.natCard_dual_not_ker_ge_submodule`,
  `Grassmannian.natCard_dual_pair_not_ker_ge_submodule`.
- **Projective subspace and hyperplane incidence counts** (`Projectivization.Subspace`):
  `Projectivization.Subspace.mem_iff_submodule_le`,
  `Projectivization.Subspace.equivGrassmannian`,
  `Projectivization.Subspace.natCard_of_finrank_eq`,
  `Projectivization.Subspace.natCard_of_finrank_eq_and_le`,
  `Projectivization.Subspace.natCard_of_le_and_finrank_eq`,
  `Projectivization.Subspace.natCard_hyperplanes`,
  `Projectivization.Subspace.natCard_hyperplanes_mem`,
  `Projectivization.Subspace.natCard_hyperplanes_notMem`,
  `Projectivization.Subspace.natCard_hyperplanes_mem_pair`,
  `Projectivization.Subspace.natCard_hyperplanes_mem_and_notMem`.
- **Finite-field witnesses over $\mathbb{F}_2$ and $\mathbb{F}_3$**:
  `Grassmannian.natCard_two_fin_four_zmod_two`,
  `Grassmannian.natCard_flag_two_one_fin_three_zmod_two`,
  `Grassmannian.natCard_two_fin_four_zmod_three`,
  `Grassmannian.natCard_dual_pair_coordPlane_fin_three_zmod_three`,
  `Projectivization.Subspace.natCard_hyperplanes_fin_four_zmod_two`,
  `Projectivization.Subspace.natCard_hyperplanes_mem_pair_fin_four_zmod_two`,
  `Projectivization.Subspace.natCard_hyperplanes_fin_three_zmod_three`,
  `Projectivization.Subspace.natCard_hyperplanes_mem_fin_three_zmod_three`,
  `Projectivization.Subspace.natCard_hyperplanes_mem_pair_fin_three_zmod_three`.

## References

* Sudhir R. Ghorpade, Rati Ludhani, *On the Minimum Distance, Minimum Weight Codewords, and the
  Dimension of Projective Reed-Muller Codes*, arXiv:2309.10196 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace Grassmannian

/-! ### Internal Cardinality Helpers -/

private lemma natCard_sigma_const {α : Type*} [Finite α] {β : α → Type*} [∀ a, Finite (β a)]
    (c : ℕ) (hc : ∀ a, Nat.card (β a) = c) :
    Nat.card (Σ a, β a) = Nat.card α * c := by
  cases nonempty_fintype α
  have _ : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum : ∑ a : α, Fintype.card (β a) = ∑ _ : α, c :=
    Finset.sum_congr rfl fun a _ ↦ by rw [← Nat.card_eq_fintype_card, hc a]
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma natCard_subtype_not {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card {x : α // ¬ p x} = Nat.card α - Nat.card {x : α // p x} := by
  classical
  have hsum : Nat.card ({x : α // p x} ⊕ {x : α // ¬ p x}) = Nat.card α :=
    Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum] at hsum; omega

private def subtypeProdEquivSigma {α : Type*} {β : Type*} (r : α → β → Prop) :
    {x : α × β // r x.1 x.2} ≃ Σ a : α, {b : β // r a b} where
  toFun x := ⟨x.val.1, ⟨x.val.2, x.property⟩⟩
  invFun s := ⟨(s.1, s.2.val), s.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def subtypeProdEquivSigmaRight {α : Type*} {β : Type*} (r : α → β → Prop) :
    {x : α × β // r x.1 x.2} ≃ Σ b : β, {a : α // r a b} where
  toFun x := ⟨x.val.2, ⟨x.val.1, x.property⟩⟩
  invFun s := ⟨(s.2.val, s.1), s.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def subtypeProdAndEquivSigma {α : Type*} {β : Type*}
    (p : α → Prop) (q : α → β → Prop) :
    {x : α × β // p x.1 ∧ q x.1 x.2} ≃ Σ a : {a : α // p a}, {b : β // q a.val b} where
  toFun x := ⟨⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩⟩
  invFun s := ⟨(s.1.val, s.2.val), ⟨s.1.property, s.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Finiteness, Submodule Equivalence, and Gaussian-Binomial Cardinality -/

section FiniteCardinality

/-- Over any division ring $K$, if the ambient left $K$-module $V$ is finite as a set, then the
subspace Grassmannian $\mathrm{Gr}_K(k, V)$ is finite. -/
instance instFinite {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] [Finite V] : Finite (Grassmannian K k V) :=
  Finite.of_injective Grassmannian.submodule Grassmannian.submodule_injective

/-- Over a finite division ring $K$ and a finite-dimensional left $K$-vector space $V$, the
subspace Grassmannian $\mathrm{Gr}_K(k, V)$ is finite. -/
instance instFiniteOfFiniteDimensional {K : Type*} [DivisionRing K] [Finite K] {k : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Finite (Grassmannian K k V) := by
  have : Finite V := Module.finite_of_finite K; infer_instance

/-- Over a finite-dimensional left $K$-vector space $V$, the Grassmannian $\mathrm{Gr}_K(k, V)$ is
empty whenever $\dim_K V < k$. -/
theorem isEmpty_of_finrank_lt {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (h : Module.finrank K V < k) :
    IsEmpty (Grassmannian K k V) :=
  ⟨fun U ↦ absurd (Submodule.finrank_le U.submodule) (by rw [U.finrank_submodule]; omega)⟩

/-- Over a finite-dimensional left $K$-vector space $V$, the Grassmannian $\mathrm{Gr}_K(k, V)$ is
nonempty if and only if $k \le \dim_K V$. -/
theorem nonempty_iff {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Nonempty (Grassmannian K k V) ↔ k ≤ Module.finrank K V := by
  refine ⟨fun ⟨U⟩ ↦ U.finrank_submodule ▸ Submodule.finrank_le U.submodule, fun hk ↦ ?_⟩
  obtain ⟨U, -, hU⟩ :=
    Submodule.exists_le_and_finrank_eq (⊤ : Submodule K V) (by simpa using hk)
  exact ⟨⟨U, inferInstance, hU⟩⟩

/-- Canonical bijection between $\mathrm{Gr}_K(k, V)$ and the subtype of $k$-dimensional
submodules of a finite-dimensional left $K$-vector space $V$. -/
def equivSubmoduleFinrankEq (K : Type*) [DivisionRing K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Grassmannian K k V ≃ {U : Submodule K V // Module.finrank K U = k} where
  toFun U := ⟨U.submodule, U.finrank_submodule⟩
  invFun U := ⟨U.val, inferInstance, U.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit forward formula for `Grassmannian.equivSubmoduleFinrankEq`. -/
theorem equivSubmoduleFinrankEq_def (K : Type*) [DivisionRing K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    (equivSubmoduleFinrankEq K k V :
      Grassmannian K k V → {U : Submodule K V // Module.finrank K U = k}) =
      fun U ↦ ⟨U.submodule, U.finrank_submodule⟩ := by rfl

/-- Evaluating `Grassmannian.equivSubmoduleFinrankEq` preserves the underlying submodule. -/
@[simp]
theorem coe_equivSubmoduleFinrankEq_apply {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (U : Grassmannian K k V) :
    (equivSubmoduleFinrankEq K k V U : Submodule K V) = U.submodule := by rfl

/-- Evaluating the inverse of `Grassmannian.equivSubmoduleFinrankEq` preserves the underlying
submodule. -/
@[simp]
theorem submodule_equivSubmoduleFinrankEq_symm_apply {K : Type*} [DivisionRing K] {k : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U : {U : Submodule K V // Module.finrank K U = k}) :
    ((equivSubmoduleFinrankEq K k V).symm U).submodule = U.val := by rfl

/-- **Gaussian-Binomial Cardinality of Finite Grassmannians**: over a finite division ring $K$ of
cardinality $q = \mathrm{Nat.card}\,K$, the cardinality of $\mathrm{Gr}_K(k, V)$ for any
finite-dimensional left $K$-vector space $V$ equals $\binom{\dim_K V}{k}_q$. -/
theorem natCard_eq_qBinom (K : Type*) [DivisionRing K] [Finite K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Nat.card (Grassmannian K k V) = qBinom (Nat.card K) (Module.finrank K V) k :=
  (Nat.card_congr (equivSubmoduleFinrankEq K k V)).trans (Submodule.natCard_finrank_eq k)

/-- `Fintype.card` bridge for `Grassmannian.natCard_eq_qBinom`: over a finite division ring $K$
equipped with `[Fintype K]`, any `Fintype` structure on $\mathrm{Gr}_K(k, V)$ has cardinality
$\binom{\dim_K V}{k}_{|K|}$. -/
theorem card_eq_qBinom (K : Type*) [DivisionRing K] [Fintype K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype (Grassmannian K k V)] :
    Fintype.card (Grassmannian K k V) = qBinom (Fintype.card K) (Module.finrank K V) k := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := K), natCard_eq_qBinom]

/-- Multiplicative step recurrence relating the cardinalities of $\mathrm{Gr}_K(k + 1, V)$ and
$\mathrm{Gr}_K(k, V)$ over a finite division ring $K$. -/
theorem natCard_succ_mul_pow_sub_one (K : Type*) [DivisionRing K] [Finite K] (k : ℕ)
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Nat.card (Grassmannian K (k + 1) V) * (Nat.card K ^ (k + 1) - 1) =
      Nat.card (Grassmannian K k V) * (Nat.card K ^ (Module.finrank K V - k) - 1) := by
  rw [natCard_eq_qBinom, natCard_eq_qBinom, qBinom_mul_pow_sub_one]

/-- Complementary-dimension duality for finite Grassmannians: for $k \le \dim_K V$,
$|\mathrm{Gr}_K(\dim_K V - k, V)| = |\mathrm{Gr}_K(k, V)|$. -/
theorem natCard_sub_finrank (K : Type*) [DivisionRing K] [Finite K] {k : ℕ} (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (hk : k ≤ Module.finrank K V) :
    Nat.card (Grassmannian K (Module.finrank K V - k) V) = Nat.card (Grassmannian K k V) := by
  rw [natCard_eq_qBinom, natCard_eq_qBinom, qBinom_symm _ hk]

end FiniteCardinality

/-! ### Containment Fibers and Nested Flag Cardinality -/

section SubtypeFiber

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Canonical bijection between $h$-dimensional subspaces of $V$ contained in a submodule $E \le V$
and the Grassmannian $\mathrm{Gr}_K(h, E)$ of $E$ itself, defined by pullback and pushforward along
$E \hookrightarrow V$. -/
def subtypeLeEquiv (E : Submodule K V) (h : ℕ) :
    {H : Grassmannian K h V // H.submodule ≤ E} ≃ Grassmannian K h E where
  toFun H :=
    ⟨H.val.submodule.comap E.subtype,
      Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe H.property).symm,
      (Submodule.comapSubtypeEquivOfLe H.property).finrank_eq.trans H.val.finrank_submodule⟩
  invFun U :=
    ⟨U.map E.subtype E.injective_subtype,
      (U.map_submodule E.subtype E.injective_subtype).trans_le
        (Submodule.map_subtype_le E U.submodule)⟩
  left_inv H := by
    apply Subtype.ext; apply Grassmannian.ext
    change (H.val.submodule.comap E.subtype).map E.subtype = H.val.submodule
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr H.property]
  right_inv U := by
    apply Grassmannian.ext
    change (U.submodule.map E.subtype).comap E.subtype = U.submodule
    exact Submodule.comap_map_eq_of_injective E.injective_subtype U.submodule

/-- Explicit forward characterization of `Grassmannian.subtypeLeEquiv`. -/
theorem subtypeLeEquiv_def (E : Submodule K V) (h : ℕ) :
    (subtypeLeEquiv E h :
      {H : Grassmannian K h V // H.submodule ≤ E} → Grassmannian K h E) =
      fun H ↦ ⟨H.val.submodule.comap E.subtype,
        Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe H.property).symm,
        (Submodule.comapSubtypeEquivOfLe H.property).finrank_eq.trans H.val.finrank_submodule⟩ :=
            by rfl

/-- Underlying submodule of `Grassmannian.subtypeLeEquiv` applied to $H$. -/
@[simp]
theorem submodule_subtypeLeEquiv_apply (E : Submodule K V) (h : ℕ)
    (H : {H : Grassmannian K h V // H.submodule ≤ E}) :
    (subtypeLeEquiv E h H).submodule = H.val.submodule.comap E.subtype := by rfl

/-- Applying the inverse of `Grassmannian.subtypeLeEquiv` pushes forward along `E.subtype`. -/
@[simp]
theorem coe_subtypeLeEquiv_symm_apply (E : Submodule K V) (h : ℕ) (U : Grassmannian K h E) :
    ((subtypeLeEquiv E h).symm U : Grassmannian K h V) =
      U.map E.subtype E.injective_subtype := by rfl

end SubtypeFiber

section QuotientFiberAndFlags

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma finrank_map_mkQ_of_le {P W : Submodule K V} (hPW : P ≤ W) :
    Module.finrank K ↥(W.map P.mkQ) = Module.finrank K W - Module.finrank K P := by
  let f : W →ₗ[K] V ⧸ P := P.mkQ.domRestrict W
  have hker : LinearMap.ker f = P.comap W.subtype := by
    ext x; simp [f, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hrange : LinearMap.range f = W.map P.mkQ := by
    ext y; simp only [LinearMap.mem_range, Subtype.exists, Submodule.mem_map]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩
  have hadd := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe hPW).finrank_eq] at hadd; omega

private lemma finrank_comap_mkQ (P : Submodule K V) (Q : Submodule K (V ⧸ P)) :
    Module.finrank K ↥(Q.comap P.mkQ) = Module.finrank K P + Module.finrank K Q := by
  have hle : P ≤ Q.comap P.mkQ := fun x hx ↦ by
    simp [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hx]
  have hmap : (Q.comap P.mkQ).map P.mkQ = Q :=
    Submodule.map_comap_eq_of_surjective P.mkQ_surjective Q
  have hsub := finrank_map_mkQ_of_le hle; rw [hmap] at hsub
  have hmono : Module.finrank K P ≤ Module.finrank K ↥(Q.comap P.mkQ) := Submodule.finrank_mono hle
  omega

/-- Canonical bijection between $k$-dimensional subspaces of a finite-dimensional vector space $V$
containing a submodule $P \le V$ (with $\dim_K P \le k$) and the quotient Grassmannian
$\mathrm{Gr}_K(k - \dim_K P, V / P)$. -/
noncomputable def quotientGeEquiv {P : Submodule K V} {k : ℕ} (hPk : Module.finrank K P ≤ k) :
    {W : Grassmannian K k V // P ≤ W.submodule} ≃
      Grassmannian K (k - Module.finrank K P) (V ⧸ P) where
  toFun W :=
    ⟨W.val.submodule.map P.mkQ, inferInstance, by
      rw [finrank_map_mkQ_of_le W.property, W.val.finrank_submodule]⟩
  invFun Q :=
    ⟨⟨Q.submodule.comap P.mkQ,
        (Submodule.isGrassmannianSubspace_iff _ _).mpr ⟨inferInstance, by
          rw [finrank_comap_mkQ, Q.finrank_submodule, Nat.add_sub_of_le hPk]⟩⟩,
      fun x hx ↦ by
        change P.mkQ x ∈ Q.submodule
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hx]
        exact Q.submodule.zero_mem⟩
  left_inv W := by
    apply Subtype.ext; apply Grassmannian.ext
    change (W.val.submodule.map P.mkQ).comap P.mkQ = W.val.submodule
    rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr W.property]
  right_inv Q := by
    apply Grassmannian.ext
    change (Q.submodule.comap P.mkQ).map P.mkQ = Q.submodule
    exact Submodule.map_comap_eq_of_surjective P.mkQ_surjective Q.submodule

/-- Explicit unapplied forward formula for `Grassmannian.quotientGeEquiv`. -/
theorem quotientGeEquiv_def {P : Submodule K V} {k : ℕ} (hPk : Module.finrank K P ≤ k) :
    (quotientGeEquiv hPk :
      {W : Grassmannian K k V // P ≤ W.submodule} →
        Grassmannian K (k - Module.finrank K P) (V ⧸ P)) =
      fun W ↦ ⟨W.val.submodule.map P.mkQ, inferInstance, by
        rw [finrank_map_mkQ_of_le W.property, W.val.finrank_submodule]⟩ := by rfl

/-- Underlying submodule of `Grassmannian.quotientGeEquiv` applied to $W$. -/
@[simp]
theorem submodule_quotientGeEquiv_apply {P : Submodule K V} {k : ℕ}
    (hPk : Module.finrank K P ≤ k) (W : {W : Grassmannian K k V // P ≤ W.submodule}) :
    (quotientGeEquiv hPk W).submodule = W.val.submodule.map P.mkQ := by rfl

/-- Underlying submodule of `(Grassmannian.quotientGeEquiv hPk).symm` applied to $Q$. -/
@[simp]
theorem submodule_coe_quotientGeEquiv_symm_apply {P : Submodule K V} {k : ℕ}
    (hPk : Module.finrank K P ≤ k) (Q : Grassmannian K (k - Module.finrank K P) (V ⧸ P)) :
    ((quotientGeEquiv hPk).symm Q : Grassmannian K k V).submodule = Q.submodule.comap P.mkQ := by
  rfl

section FiniteFlags

variable [Finite K]

/-- Over a finite division ring $K$ of cardinality $q = \mathrm{Nat.card}\,K$, the number of points
$H \in \mathrm{Gr}_K(h, V)$ contained in a submodule $E \le V$ is $\binom{\dim_K E}{h}_q$. -/
theorem natCard_le_submodule (E : Submodule K V) (h : ℕ) :
    Nat.card {H : Grassmannian K h V // H.submodule ≤ E} =
      qBinom (Nat.card K) (Module.finrank K E) h :=
  (Nat.card_congr (subtypeLeEquiv E h)).trans (natCard_eq_qBinom K h E)

/-- Over a finite division ring $K$ of cardinality $q = \mathrm{Nat.card}\,K$, for any submodule
$P \le V$ with $\dim_K P \le k$, the number of points $W \in \mathrm{Gr}_K(k, V)$ containing $P$
is $\binom{\dim_K V - \dim_K P}{k - \dim_K P}_q$. -/
theorem natCard_submodule_le {P : Submodule K V} {k : ℕ} (hPk : Module.finrank K P ≤ k) :
    Nat.card {W : Grassmannian K k V // P ≤ W.submodule} =
      qBinom (Nat.card K) (Module.finrank K V - Module.finrank K P) (k - Module.finrank K P) := by
  rw [Nat.card_congr (quotientGeEquiv hPk), natCard_eq_qBinom]; congr 1
  have hadd := Submodule.finrank_quotient_add_finrank P; omega

/-- **Nested Grassmannian Flag Cardinality**: over a finite division ring $K$ of cardinality
$q = \mathrm{Nat.card}\,K$ and a finite-dimensional left $K$-vector space $V$, for all
$k, h \in \mathbb{N}$ the number of nested pairs $(E, H) \in \mathrm{Gr}_K(k, V) \times
\mathrm{Gr}_K(h, V)$ with $H \le E$ equals $\binom{\dim_K V}{k}_q \binom{k}{h}_q$. -/
theorem natCard_flag_le (k h : ℕ) :
    Nat.card {p : Grassmannian K k V × Grassmannian K h V // p.2.submodule ≤ p.1.submodule} =
      qBinom (Nat.card K) (Module.finrank K V) k * qBinom (Nat.card K) k h := by
  rw [Nat.card_congr
      (subtypeProdEquivSigma
        (fun (E : Grassmannian K k V) (H : Grassmannian K h V) ↦ H.submodule ≤ E.submodule)),
    natCard_sigma_const (qBinom (Nat.card K) k h) fun E ↦ by
      rw [natCard_le_submodule E.submodule h, E.finrank_submodule],
    natCard_eq_qBinom]

/-- Symmetric-order nested flag cardinality: for all $h, k \in \mathbb{N}$, the number of nested
pairs $(H, E) \in \mathrm{Gr}_K(h, V) \times \mathrm{Gr}_K(k, V)$ with $H \le E$ equals
$\binom{\dim_K V}{k}_q \binom{k}{h}_q$. -/
theorem natCard_flag_le_swap (h k : ℕ) :
    Nat.card {p : Grassmannian K h V × Grassmannian K k V // p.1.submodule ≤ p.2.submodule} =
      qBinom (Nat.card K) (Module.finrank K V) k * qBinom (Nat.card K) k h := by
  let e :
      {p : Grassmannian K h V × Grassmannian K k V // p.1.submodule ≤ p.2.submodule} ≃
        {p : Grassmannian K k V × Grassmannian K h V // p.2.submodule ≤ p.1.submodule} :=
    ⟨fun p ↦ ⟨p.val.swap, p.property⟩, fun p ↦ ⟨p.val.swap, p.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Nat.card_congr e).trans (natCard_flag_le k h)

/-- Quotient-fiber form of the nested flag cardinality: when $h \le k$, fibering over the lower
subspace $H \in \mathrm{Gr}_K(h, V)$ yields
$\binom{\dim_K V}{h}_q \binom{\dim_K V - h}{k - h}_q$. -/
theorem natCard_flag_le_eq_mul_sub {k h : ℕ} (hhk : h ≤ k) :
    Nat.card {p : Grassmannian K k V × Grassmannian K h V // p.2.submodule ≤ p.1.submodule} =
      qBinom (Nat.card K) (Module.finrank K V) h *
        qBinom (Nat.card K) (Module.finrank K V - h) (k - h) := by
  rw [Nat.card_congr
      (subtypeProdEquivSigmaRight
        (fun (E : Grassmannian K k V) (H : Grassmannian K h V) ↦ H.submodule ≤ E.submodule)),
    natCard_sigma_const (qBinom (Nat.card K) (Module.finrank K V - h) (k - h)) fun H ↦ by
      have hH : Module.finrank K H.submodule ≤ k := H.finrank_submodule.trans_le hhk
      rw [natCard_submodule_le hH, H.finrank_submodule],
    natCard_eq_qBinom]

end FiniteFlags

end QuotientFiberAndFlags

/-! ### Linear-Functional Vanishing and Non-Vanishing Incidence Counts -/

section DualIncidence

/-- Over a field $K$, if $W \le V$ is a finite-dimensional subspace and $\varphi \in V^*$ does not
vanish identically on $W$ ($\neg (W \le \ker \varphi)$), then $W \sqcap \ker \varphi$ has dimension
$\dim_K W - 1$. -/
theorem finrank_inf_ker_of_not_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : Submodule K V} [FiniteDimensional K W] {φ : Module.Dual K V}
    (hφ : ¬ W ≤ LinearMap.ker φ) :
    Module.finrank K ↥(W ⊓ LinearMap.ker φ) = Module.finrank K W - 1 := by
  obtain ⟨w, hwW, hw0⟩ := not_le_iff_exists_mem_notMem.mp hφ
  rw [LinearMap.mem_ker] at hw0
  let f : W →ₗ[K] K := φ.domRestrict W
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]; intro c _
    refine ⟨⟨(c * (φ w)⁻¹) • w, Submodule.smul_mem W _ hwW⟩, ?_⟩
    simp [f, mul_assoc, inv_mul_cancel₀ hw0]
  have hker : LinearMap.ker f = (W ⊓ LinearMap.ker φ).comap W.subtype := by ext u; simp [f]
  have hadd := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self, hker,
    (Submodule.comapSubtypeEquivOfLe (inf_le_left : W ⊓ LinearMap.ker φ ≤ W)).finrank_eq] at hadd
  omega

section FiniteFieldDual

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma natCard_dual_eq_pow :
    Nat.card (Module.Dual K V) = Nat.card K ^ Module.finrank K V := by
  have : Finite (Module.Dual K V) := Module.finite_of_finite K
  cases nonempty_fintype K; cases nonempty_fintype (Module.Dual K V)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := K) (V := Module.Dual K V), Subspace.dual_finrank_eq]

/-- Over a finite field $K$ of cardinality $q = \mathrm{Nat.card}\,K$ and a finite-dimensional
$K$-vector space $V$, the number of linear functionals $\varphi \in V^*$ whose kernel contains a
subspace $W \le V$ equals $q^{\dim_K V - \dim_K W}$. -/
theorem natCard_dual_ker_ge (W : Submodule K V) :
    Nat.card {φ : Module.Dual K V // W ≤ LinearMap.ker φ} =
      Nat.card K ^ (Module.finrank K V - Module.finrank K W) := by
  let e : {φ : Module.Dual K V // W ≤ LinearMap.ker φ} ≃ W.dualAnnihilator :=
    Equiv.subtypeEquivRight fun φ ↦ by
      rw [Submodule.mem_dualAnnihilator]; exact ⟨fun h w hw ↦ h hw, fun h w hw ↦ h w hw⟩
  have : Finite W.dualAnnihilator := Module.finite_of_finite K
  cases nonempty_fintype K; cases nonempty_fintype W.dualAnnihilator
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := K) (V := W.dualAnnihilator)]
  congr 1; omega

/-- Elementwise vanishing formulation of `Grassmannian.natCard_dual_ker_ge`: the number of linear
functionals $\varphi \in V^*$ satisfying $\forall w \in W,\; \varphi(w) = 0$ equals
$q^{\dim_K V - \dim_K W}$. -/
theorem natCard_dual_forall_eq_zero (W : Submodule K V) :
    Nat.card {φ : Module.Dual K V // ∀ w ∈ W, φ w = 0} =
      Nat.card K ^ (Module.finrank K V - Module.finrank K W) :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)).trans (natCard_dual_ker_ge W)

/-- Over a finite field $K$ of cardinality $q = \mathrm{Nat.card}\,K$, the number of linear
functionals $\varphi \in V^*$ that do not vanish identically on $W \le V$ ($\neg (W \le
\ker \varphi)$) equals $q^{\dim_K V} - q^{\dim_K V - \dim_K W}$. -/
theorem natCard_dual_not_ker_ge (W : Submodule K V) :
    Nat.card {φ : Module.Dual K V // ¬ W ≤ LinearMap.ker φ} =
      Nat.card K ^ Module.finrank K V -
        Nat.card K ^ (Module.finrank K V - Module.finrank K W) := by
  have : Finite (Module.Dual K V) := Module.finite_of_finite K
  rw [natCard_subtype_not (fun φ : Module.Dual K V ↦ W ≤ LinearMap.ker φ), natCard_dual_eq_pow,
    natCard_dual_ker_ge]

/-- Elementwise non-vanishing formulation of `Grassmannian.natCard_dual_not_ker_ge`: the number of
linear functionals $\varphi \in V^*$ satisfying $\neg \forall w \in W,\; \varphi(w) = 0$ equals
$q^{\dim_K V} - q^{\dim_K V - \dim_K W}$. -/
theorem natCard_dual_not_forall_eq_zero (W : Submodule K V) :
    Nat.card {φ : Module.Dual K V // ¬ ∀ w ∈ W, φ w = 0} =
      Nat.card K ^ Module.finrank K V -
        Nat.card K ^ (Module.finrank K V - Module.finrank K W) :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)).trans (natCard_dual_not_ker_ge W)

/-- **Dual-Pair Non-Vanishing Incidence Count**: over a finite field $K$ of cardinality
$q = \mathrm{Nat.card}\,K$ and a finite-dimensional $K$-vector space $V$ of dimension
$n = \dim_K V$, for any subspace $W \le V$ of dimension $r = \dim_K W$, the number of ordered pairs
$(\varphi_1, \varphi_2) \in V^* \times V^*$ satisfying $\neg (W \le \ker \varphi_1)$ and
$\neg (W \sqcap \ker \varphi_1 \le \ker \varphi_2)$ equals
$(q^n - q^{n - r})(q^n - q^{n - r + 1})$. -/
theorem natCard_dual_pair_not_ker_ge (W : Submodule K V) :
    Nat.card
        {p : Module.Dual K V × Module.Dual K V //
          ¬ (W ≤ LinearMap.ker p.1) ∧ ¬ (W ⊓ LinearMap.ker p.1 ≤ LinearMap.ker p.2)} =
      (Nat.card K ^ Module.finrank K V -
          Nat.card K ^ (Module.finrank K V - Module.finrank K W)) *
        (Nat.card K ^ Module.finrank K V -
          Nat.card K ^ (Module.finrank K V - Module.finrank K W + 1)) := by
  have : Finite (Module.Dual K V) := Module.finite_of_finite K
  rcases eq_zero_or_pos (Module.finrank K W) with hr0 | hrpos
  · have hW : W = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have : IsEmpty
        {p : Module.Dual K V × Module.Dual K V //
          ¬ (W ≤ LinearMap.ker p.1) ∧ ¬ (W ⊓ LinearMap.ker p.1 ≤ LinearMap.ker p.2)} :=
      ⟨fun p ↦ p.property.1 (hW.trans_le bot_le)⟩
    rw [Nat.card_of_isEmpty, hr0, Nat.sub_zero, Nat.sub_self, zero_mul]
  · have hWV : Module.finrank K W ≤ Module.finrank K V := Submodule.finrank_le W
    rw [Nat.card_congr
      (subtypeProdAndEquivSigma
        (fun φ₁ : Module.Dual K V ↦ ¬ W ≤ LinearMap.ker φ₁)
        (fun φ₁ φ₂ ↦ ¬ W ⊓ LinearMap.ker φ₁ ≤ LinearMap.ker φ₂)),
      natCard_sigma_const
        (Nat.card K ^ Module.finrank K V -
          Nat.card K ^ (Module.finrank K V - Module.finrank K W + 1))
        fun φ₁ ↦ by
          rw [natCard_dual_not_ker_ge
              (W ⊓ LinearMap.ker φ₁.val), finrank_inf_ker_of_not_le φ₁.property]
          congr 2; omega,
      natCard_dual_not_ker_ge]

/-- Specialization of `Grassmannian.natCard_dual_ker_ge` to $E \in \mathrm{Gr}_K(r, V)$. -/
theorem natCard_dual_ker_ge_submodule {r : ℕ} (E : Grassmannian K r V) :
    Nat.card {φ : Module.Dual K V // E.submodule ≤ LinearMap.ker φ} =
      Nat.card K ^ (Module.finrank K V - r) := by
  rw [natCard_dual_ker_ge, E.finrank_submodule]

/-- Specialization of `Grassmannian.natCard_dual_forall_eq_zero` to $E \in \mathrm{Gr}_K(r, V)$. -/
theorem natCard_dual_forall_eq_zero_submodule {r : ℕ} (E : Grassmannian K r V) :
    Nat.card {φ : Module.Dual K V // ∀ w ∈ E.submodule, φ w = 0} =
      Nat.card K ^ (Module.finrank K V - r) := by
  rw [natCard_dual_forall_eq_zero, E.finrank_submodule]

/-- Specialization of `Grassmannian.natCard_dual_not_ker_ge` to $E \in \mathrm{Gr}_K(r, V)$. -/
theorem natCard_dual_not_ker_ge_submodule {r : ℕ} (E : Grassmannian K r V) :
    Nat.card {φ : Module.Dual K V // ¬ E.submodule ≤ LinearMap.ker φ} =
      Nat.card K ^ Module.finrank K V - Nat.card K ^ (Module.finrank K V - r) := by
  rw [natCard_dual_not_ker_ge, E.finrank_submodule]

/-- Specialization of `Grassmannian.natCard_dual_not_forall_eq_zero` to
$E \in \mathrm{Gr}_K(r, V)$. -/
theorem natCard_dual_not_forall_eq_zero_submodule {r : ℕ} (E : Grassmannian K r V) :
    Nat.card {φ : Module.Dual K V // ¬ ∀ w ∈ E.submodule, φ w = 0} =
      Nat.card K ^ Module.finrank K V - Nat.card K ^ (Module.finrank K V - r) := by
  rw [natCard_dual_not_forall_eq_zero, E.finrank_submodule]

/-- Specialization of `Grassmannian.natCard_dual_pair_not_ker_ge` to
$E \in \mathrm{Gr}_K(r, V)$. -/
theorem natCard_dual_pair_not_ker_ge_submodule {r : ℕ} (E : Grassmannian K r V) :
    Nat.card
        {p : Module.Dual K V × Module.Dual K V //
          ¬ (E.submodule ≤ LinearMap.ker p.1) ∧
            ¬ (E.submodule ⊓ LinearMap.ker p.1 ≤ LinearMap.ker p.2)} =
      (Nat.card K ^ Module.finrank K V - Nat.card K ^ (Module.finrank K V - r)) *
        (Nat.card K ^ Module.finrank K V - Nat.card K ^ (Module.finrank K V - r + 1)) := by
  rw [natCard_dual_pair_not_ker_ge, E.finrank_submodule]

end FiniteFieldDual

end DualIncidence

end Grassmannian

/-! ### Projective Subspace and Hyperplane Incidence Counts -/

namespace Projectivization

open scoped LinearAlgebra.Projectivization

namespace Subspace

section DivisionRingEquiv

/-- A projective point $P \in \mathbb{P}_K(V)$ belongs to a projective subspace $E$ if and only if
its $1$-dimensional submodule $P.\mathrm{submodule}$ is contained in $E.\mathrm{submodule}$. -/
theorem mem_iff_submodule_le {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {E : Subspace K V} {P : ℙ K V} :
    P ∈ E ↔ P.submodule ≤ E.submodule := by
  have h := Submodule.mem_projectivization_iff_submodule_le E.submodule P
  rwa [Subspace.submodule.symm_apply_apply] at h

/-- Canonical bijection between projective subspaces $E \subseteq \mathbb{P}_K(V)$ whose underlying
submodule has dimension $r$ and the Grassmannian $\mathrm{Gr}_K(r, V)$ for a finite-dimensional
left $K$-vector space $V$. -/
def equivGrassmannian (K : Type*) [DivisionRing K] (r : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    {E : Subspace K V // Module.finrank K E.submodule = r} ≃ Grassmannian K r V where
  toFun E := ⟨E.val.submodule, inferInstance, E.property⟩
  invFun U :=
    ⟨U.submodule.projectivization, by
      rw [Submodule.projectivization, Subspace.submodule.apply_symm_apply, U.finrank_submodule]⟩
  left_inv E := Subtype.ext (Subspace.submodule.symm_apply_apply E.val)
  right_inv U := Grassmannian.ext (Subspace.submodule.apply_symm_apply U.submodule)

/-- Explicit forward formula for `Projectivization.Subspace.equivGrassmannian`. -/
theorem equivGrassmannian_def (K : Type*) [DivisionRing K] (r : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    (equivGrassmannian K r V :
      {E : Subspace K V // Module.finrank K E.submodule = r} → Grassmannian K r V) =
      fun E ↦ ⟨E.val.submodule, inferInstance, E.property⟩ := by rfl

/-- Applying `Projectivization.Subspace.equivGrassmannian` preserves the underlying submodule. -/
@[simp]
theorem submodule_equivGrassmannian_apply {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {r : ℕ}
    (E : {E : Subspace K V // Module.finrank K E.submodule = r}) :
    (equivGrassmannian K r V E).submodule = E.val.submodule := by rfl

/-- Applying the inverse of `Projectivization.Subspace.equivGrassmannian` produces the
projectivization of the underlying submodule. -/
@[simp]
theorem coe_equivGrassmannian_symm_apply {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {r : ℕ} (U : Grassmannian K r V) :
    ((equivGrassmannian K r V).symm U : Subspace K V) = U.submodule.projectivization := by rfl

end DivisionRingEquiv

section FiniteIncidence

variable {K V : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

private lemma natCard_subtype_not_of_subspace {p : Subspace K V → Prop} (q : Subspace K V → Prop) :
    Nat.card {H : Subspace K V // p H ∧ ¬ q H} =
      Nat.card {H : Subspace K V // p H} - Nat.card {H : Subspace K V // p H ∧ q H} := by
  have : Finite V := Module.finite_of_finite K
  have : Finite (Subspace K V) := Finite.of_equiv _ Subspace.submodule.symm.toEquiv
  let eAll : {x : {H : Subspace K V // p H} // q x.val} ≃ {H : Subspace K V // p H ∧ q H} :=
    ⟨fun x ↦ ⟨x.val.val, x.val.property, x.property⟩, fun y ↦ ⟨⟨y.val, y.property.1⟩,
        y.property.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eNot : {x : {H : Subspace K V // p H} // ¬ q x.val} ≃ {H : Subspace K V // p H ∧ ¬ q H} :=
    ⟨fun x ↦ ⟨x.val.val, x.val.property, x.property⟩, fun y ↦ ⟨⟨y.val, y.property.1⟩,
        y.property.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  classical
  have hsum :
      Nat.card ({x : {H : Subspace K V // p H} // q x.val} ⊕
        {x : {H : Subspace K V // p H} // ¬ q x.val}) =
        Nat.card {H : Subspace K V // p H} :=
    Nat.card_congr (Equiv.sumCompl fun x : {H : Subspace K V // p H} ↦ q x.val)
  rw [Nat.card_sum, Nat.card_congr eAll, Nat.card_congr eNot] at hsum; omega

/-- Over a finite division ring $K$ of cardinality $q = \mathrm{Nat.card}\,K$, the number of
projective subspaces $E \subseteq \mathbb{P}_K(V)$ whose underlying submodule has dimension $r$
equals $\binom{\dim_K V}{r}_q$. -/
theorem natCard_of_finrank_eq (r : ℕ) :
    Nat.card {E : Subspace K V // Module.finrank K E.submodule = r} =
      qBinom (Nat.card K) (Module.finrank K V) r :=
  (Nat.card_congr (equivGrassmannian K r V)).trans (Grassmannian.natCard_eq_qBinom K r V)

/-- Over a finite division ring $K$ of cardinality $q = \mathrm{Nat.card}\,K$, for any projective
subspace $L \subseteq \mathbb{P}_K(V)$ and $r \in \mathbb{N}$, the number of projective subspaces
$E \le L$ with $\dim_K E.\mathrm{submodule} = r$ equals
$\binom{\dim_K L.\mathrm{submodule}}{r}_q$. -/
theorem natCard_of_finrank_eq_and_le (L : Subspace K V) (r : ℕ) :
    Nat.card {E : Subspace K V // Module.finrank K E.submodule = r ∧ E ≤ L} =
      qBinom (Nat.card K) (Module.finrank K L.submodule) r := by
  let e :
      {E : Subspace K V // Module.finrank K E.submodule = r ∧ E ≤ L} ≃
        {H : Grassmannian K r V // H.submodule ≤ L.submodule} :=
    { toFun := fun E ↦
        ⟨equivGrassmannian K r V ⟨E.val, E.property.1⟩, by
          rw [submodule_equivGrassmannian_apply]; exact Subspace.submodule.monotone E.property.2⟩
      invFun := fun H ↦
        ⟨((equivGrassmannian K r V).symm H.val).val,
            ((equivGrassmannian K r V).symm H.val).property, by
          rw [coe_equivGrassmannian_symm_apply, Submodule.projectivization,
            Subspace.submodule.symm_apply_le]; exact H.property⟩
      left_inv := fun E ↦ Subtype.ext (Subspace.submodule.symm_apply_apply E.val)
      right_inv := fun H ↦ Subtype.ext (Grassmannian.ext (Subspace.submodule.apply_symm_apply _)) }
  exact (Nat.card_congr e).trans (Grassmannian.natCard_le_submodule L.submodule r)

/-- Over a finite division ring $K$ of cardinality $q = \mathrm{Nat.card}\,K$, for any projective
subspace $L \subseteq \mathbb{P}_K(V)$ with $\dim_K L.\mathrm{submodule} \le r$, the number of
projective subspaces $E \ge L$ with $\dim_K E.\mathrm{submodule} = r$ equals
$\binom{\dim_K V - \dim_K L.\mathrm{submodule}}{r - \dim_K L.\mathrm{submodule}}_q$. -/
theorem natCard_of_le_and_finrank_eq {L : Subspace K V} {r : ℕ}
    (hLr : Module.finrank K L.submodule ≤ r) :
    Nat.card {E : Subspace K V // Module.finrank K E.submodule = r ∧ L ≤ E} =
      qBinom (Nat.card K) (Module.finrank K V - Module.finrank K L.submodule)
        (r - Module.finrank K L.submodule) := by
  let e :
      {E : Subspace K V // Module.finrank K E.submodule = r ∧ L ≤ E} ≃
        {W : Grassmannian K r V // L.submodule ≤ W.submodule} :=
    { toFun := fun E ↦
        ⟨equivGrassmannian K r V ⟨E.val, E.property.1⟩, by
          rw [submodule_equivGrassmannian_apply]; exact Subspace.submodule.monotone E.property.2⟩
      invFun := fun W ↦
        ⟨((equivGrassmannian K r V).symm W.val).val,
            ((equivGrassmannian K r V).symm W.val).property, by
          rw [coe_equivGrassmannian_symm_apply, Submodule.projectivization,
            Subspace.submodule.le_symm_apply]; exact W.property⟩
      left_inv := fun E ↦ Subtype.ext (Subspace.submodule.symm_apply_apply E.val)
      right_inv := fun W ↦ Subtype.ext (Grassmannian.ext (Subspace.submodule.apply_symm_apply _)) }
  exact (Nat.card_congr e).trans (Grassmannian.natCard_submodule_le hLr)

/-- **Hyperplane Cardinality**: in a projective space $\mathbb{P}_K(V)$ with $\dim_K V = m + 1$
over a finite division ring $K$ of cardinality $q = \mathrm{Nat.card}\,K$, the number of projective
hyperplanes ($\dim_K H.\mathrm{submodule} = m$) equals $\sum_{i=0}^m q^i$. -/
theorem natCard_hyperplanes {m : ℕ} (hm : Module.finrank K V = m + 1) :
    Nat.card {H : Subspace K V // Module.finrank K H.submodule = m} =
      ∑ i ∈ Finset.range (m + 1), Nat.card K ^ i := by
  have hsymm := qBinom_symm (Nat.card K) (Nat.le_succ m)
  rw [show m + 1 - m = 1 by omega] at hsymm
  rw [natCard_of_finrank_eq m, hm, ← hsymm, qBinom_one_right]

/-- **Hyperplanes Through a Point**: in $\mathbb{P}_K(V)$ with $\dim_K V = m + 1$ over a finite
division ring $K$ of cardinality $q = \mathrm{Nat.card}\,K$, for every point $P \in \mathbb{P}_K(V)$
the number of projective hyperplanes containing $P$ equals $\sum_{i=0}^{m-1} q^i$. -/
theorem natCard_hyperplanes_mem {m : ℕ} (hm : Module.finrank K V = m + 1) (P : ℙ K V) :
    Nat.card {H : Subspace K V // Module.finrank K H.submodule = m ∧ P ∈ H} =
      ∑ i ∈ Finset.range m, Nat.card K ^ i := by
  rcases eq_zero_or_pos m with rfl | hmpos
  · have : IsEmpty {H : Subspace K V // Module.finrank K H.submodule = 0 ∧ P ∈ H} :=
      ⟨fun H ↦ by
        have hle := Submodule.finrank_mono (mem_iff_submodule_le.mp H.property.2)
        rw [P.finrank_submodule, H.property.1] at hle; omega⟩
    rw [Nat.card_of_isEmpty, Finset.range_zero, Finset.sum_empty]
  · have heq :
        {H : Subspace K V // Module.finrank K H.submodule = m ∧ P ∈ H} ≃
          {H : Subspace K V // Module.finrank K H.submodule = m ∧ span {P} ≤ H} :=
      Equiv.subtypeEquivRight fun H ↦ and_congr_right fun _ ↦ by
        rw [span_le_subspace_iff, Set.singleton_subset_iff]; rfl
    have hspan : Module.finrank K (span {P}).submodule = 1 := by
      rw [submodule_span_singleton, P.finrank_submodule]
    have hsymm := qBinom_symm (Nat.card K) (Nat.sub_le m 1)
    rw [show m - (m - 1) = 1 by omega] at hsymm
    rw [Nat.card_congr heq, natCard_of_le_and_finrank_eq (by omega), hm, hspan,
      Nat.add_sub_cancel, ← hsymm, qBinom_one_right]

/-- **Hyperplanes Missing a Point**: in $\mathbb{P}_K(V)$ with $\dim_K V = m + 1$ over a finite
division ring $K$ of cardinality $q = \mathrm{Nat.card}\,K$, for every point $P \in \mathbb{P}_K(V)$
the number of projective hyperplanes not containing $P$ equals $q^m$. -/
theorem natCard_hyperplanes_notMem {m : ℕ} (hm : Module.finrank K V = m + 1) (P : ℙ K V) :
    Nat.card {H : Subspace K V // Module.finrank K H.submodule = m ∧ P ∉ H} =
      Nat.card K ^ m := by
  rw [natCard_subtype_not_of_subspace (p := fun H ↦ Module.finrank K H.submodule = m)
      (q := fun H ↦ P ∈ H),
    natCard_hyperplanes hm, natCard_hyperplanes_mem hm P, Finset.sum_range_succ,
    Nat.add_sub_cancel_left]

/-- **Hyperplanes Through Two Distinct Points**: in $\mathbb{P}_K(V)$ with $\dim_K V = m + 1$ over
a finite division ring $K$ of cardinality $q = \mathrm{Nat.card}\,K$, for any two distinct points
$P \ne Q$ in $\mathbb{P}_K(V)$ the number of projective hyperplanes containing both $P$ and $Q$
equals $\sum_{i=0}^{m-2} q^i$ (namely $\sum_{i \in \mathrm{range}(m - 1)} q^i$, vanishing for
$m \le 1$). -/
theorem natCard_hyperplanes_mem_pair {m : ℕ} (hm : Module.finrank K V = m + 1)
    {P Q : ℙ K V} (hPQ : P ≠ Q) :
    Nat.card {H : Subspace K V // Module.finrank K H.submodule = m ∧ P ∈ H ∧ Q ∈ H} =
      ∑ i ∈ Finset.range (m - 1), Nat.card K ^ i := by
  have hjoin : Module.finrank K (joinLine P Q).submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr hPQ
  rcases lt_or_ge m 2 with hlt | hge
  · have : IsEmpty {H : Subspace K V // Module.finrank K H.submodule = m ∧ P ∈ H ∧ Q ∈ H} :=
      ⟨fun H ↦ by
        have hle := Submodule.finrank_mono
          (Subspace.submodule.monotone (joinLine_le_iff.mpr H.property.2))
        rw [hjoin, H.property.1] at hle; omega⟩
    rw [Nat.card_of_isEmpty, show m - 1 = 0 by omega, Finset.range_zero, Finset.sum_empty]
  · have heq :
        {H : Subspace K V // Module.finrank K H.submodule = m ∧ P ∈ H ∧ Q ∈ H} ≃
          {H : Subspace K V // Module.finrank K H.submodule = m ∧ joinLine P Q ≤ H} :=
      Equiv.subtypeEquivRight fun H ↦ and_congr_right fun _ ↦ joinLine_le_iff.symm
    have hsymm := qBinom_symm (Nat.card K) (by omega : m - 2 ≤ m - 1)
    rw [show m - 1 - (m - 2) = 1 by omega] at hsymm
    rw [Nat.card_congr heq, natCard_of_le_and_finrank_eq (by omega), hm, hjoin,
      show m + 1 - 2 = m - 1 by omega, ← hsymm, qBinom_one_right]

/-- **Hyperplanes Separating Two Distinct Points**: in $\mathbb{P}_K(V)$ with $\dim_K V = m + 1$
over a finite division ring $K$ of cardinality $q = \mathrm{Nat.card}\,K$, for any two distinct
points $P \ne Q$ in $\mathbb{P}_K(V)$ the number of projective hyperplanes containing $P$ and not
containing $Q$ equals $q^{m - 1}$. -/
theorem natCard_hyperplanes_mem_and_notMem {m : ℕ} (hm : Module.finrank K V = m + 1)
    {P Q : ℙ K V} (hPQ : P ≠ Q) :
    Nat.card {H : Subspace K V // Module.finrank K H.submodule = m ∧ P ∈ H ∧ Q ∉ H} =
      Nat.card K ^ (m - 1) := by
  have hjoin : Module.finrank K (joinLine P Q).submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr hPQ
  have hm1 : 1 ≤ m := by
    have hle := Submodule.finrank_le (joinLine P Q).submodule; omega
  have hand :
      {H : Subspace K V // Module.finrank K H.submodule = m ∧ P ∈ H ∧ Q ∉ H} ≃
        {H : Subspace K V // (Module.finrank K H.submodule = m ∧ P ∈ H) ∧ Q ∉ H} :=
    Equiv.subtypeEquivRight fun _ ↦ and_assoc.symm
  have handBoth :
      {H : Subspace K V // (Module.finrank K H.submodule = m ∧ P ∈ H) ∧ Q ∈ H} ≃
        {H : Subspace K V // Module.finrank K H.submodule = m ∧ P ∈ H ∧ Q ∈ H} :=
    Equiv.subtypeEquivRight fun _ ↦ and_assoc
  rw [Nat.card_congr hand,
    natCard_subtype_not_of_subspace (p := fun H ↦ Module.finrank K H.submodule = m ∧ P ∈ H)
      (q := fun H ↦ Q ∈ H),
    Nat.card_congr handBoth, natCard_hyperplanes_mem hm P, natCard_hyperplanes_mem_pair hm hPQ,
    show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ,
    Nat.add_sub_cancel_left]

end FiniteIncidence

end Subspace

end Projectivization

/-! ### Concrete Finite-Field Witnesses over $\mathbb{F}_2$ and $\mathbb{F}_3$ -/

namespace Grassmannian

/-- Concrete evaluation over $\mathbb{F}_2$: the Grassmannian
$\mathrm{Gr}_{\mathbb{F}_2}(2, \mathbb{F}_2^4)$ of planes in $\mathbb{F}_2^4$ (lines in
$\mathbb{P}^3(\mathbb{F}_2)$) has cardinality $35$. -/
theorem natCard_two_fin_four_zmod_two :
    Nat.card (Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2)) = 35 := by
  rw [natCard_eq_qBinom, Nat.card_zmod, Module.finrank_fin_fun]; exact qBinom_two_four_two

/-- Concrete evaluation over $\mathbb{F}_2$: the Fano flag variety of nested pairs
$(E, H) \in \mathrm{Gr}_{\mathbb{F}_2}(2, \mathbb{F}_2^3) \times
\mathrm{Gr}_{\mathbb{F}_2}(1, \mathbb{F}_2^3)$ with $H \le E$ has cardinality $21$. -/
theorem natCard_flag_two_one_fin_three_zmod_two :
    Nat.card
      {p : Grassmannian (ZMod 2) 2 (Fin 3 → ZMod 2) ×
          Grassmannian (ZMod 2) 1 (Fin 3 → ZMod 2) //
        p.2.submodule ≤ p.1.submodule} = 21 := by
  rw [natCard_flag_le, Nat.card_zmod, Module.finrank_fin_fun]; decide

/-- Concrete evaluation over $\mathbb{F}_3$: the Grassmannian
$\mathrm{Gr}_{\mathbb{F}_3}(2, \mathbb{F}_3^4)$ of planes in $\mathbb{F}_3^4$ (lines in
$\mathbb{P}^3(\mathbb{F}_3)$) has cardinality $130$. -/
theorem natCard_two_fin_four_zmod_three :
    Nat.card (Grassmannian (ZMod 3) 2 (Fin 4 → ZMod 3)) = 130 := by
  rw [natCard_eq_qBinom, Nat.card_zmod, Module.finrank_fin_fun]; decide

private def coordPlaneZModThree : Submodule (ZMod 3) (Fin 3 → ZMod 3) :=
  LinearMap.ker (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 3 ↦ ZMod 3) 2)

private lemma finrank_coordPlaneZModThree :
    Module.finrank (ZMod 3) coordPlaneZModThree = 2 := by
  let p2 := LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 3 ↦ ZMod 3) 2
  have hrange : LinearMap.range p2 = ⊤ :=
    LinearMap.range_eq_top.mpr fun c ↦ ⟨Pi.single 2 c, by simp [p2]⟩
  have hadd := LinearMap.finrank_range_add_finrank_ker p2
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hadd
  change Module.finrank (ZMod 3) (LinearMap.ker p2) = 2; omega

/-- Concrete evaluation over $\mathbb{F}_3$: for the $2$-dimensional coordinate plane
$x_2 = 0$ in $\mathbb{F}_3^3$, there are $(3^3 - 3^1)(3^3 - 3^2) = 432$ ordered pairs of linear
functionals $(\varphi_1, \varphi_2)$ satisfying $W \not\le \ker \varphi_1$ and
$W \sqcap \ker \varphi_1 \not\le \ker \varphi_2$. -/
theorem natCard_dual_pair_coordPlane_fin_three_zmod_three :
    ∃ W : Submodule (ZMod 3) (Fin 3 → ZMod 3),
      Module.finrank (ZMod 3) W = 2 ∧
      Nat.card
        {p : Module.Dual (ZMod 3) (Fin 3 → ZMod 3) ×
            Module.Dual (ZMod 3) (Fin 3 → ZMod 3) //
          ¬ (W ≤ LinearMap.ker p.1) ∧ ¬ (W ⊓ LinearMap.ker p.1 ≤ LinearMap.ker p.2)} = 432 := by
  refine ⟨coordPlaneZModThree, finrank_coordPlaneZModThree, ?_⟩
  rw [natCard_dual_pair_not_ker_ge, finrank_coordPlaneZModThree, Nat.card_zmod,
    Module.finrank_fin_fun]; decide

end Grassmannian

namespace Projectivization

open scoped LinearAlgebra.Projectivization

namespace Subspace

private lemma single_ne_zero_zmod {p n : ℕ} [Fact p.Prime] (i : Fin (n + 1)) :
    (Pi.single i (1 : ZMod p) : Fin (n + 1) → ZMod p) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congr_fun h i)

private lemma mk_single_zero_ne_one_zmod {p n : ℕ} [Fact p.Prime] :
    Projectivization.mk (ZMod p) (Pi.single 0 (1 : ZMod p) : Fin (n + 2) → ZMod p)
        (single_ne_zero_zmod 0) ≠
      Projectivization.mk (ZMod p) (Pi.single 1 (1 : ZMod p) : Fin (n + 2) → ZMod p)
        (single_ne_zero_zmod 1) := by
  rw [ne_eq, Projectivization.mk_eq_mk_iff']
  exact fun ⟨_, hc⟩ ↦ (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using (congr_fun hc 0).symm)

/-- Concrete evaluation over $\mathbb{F}_2$: the projective $3$-space
$\mathbb{P}(\mathbb{F}_2^4)$ contains $15$ hyperplanes (projective planes). -/
theorem natCard_hyperplanes_fin_four_zmod_two :
    Nat.card
      {H : Subspace (ZMod 2) (Fin 4 → ZMod 2) //
        Module.finrank (ZMod 2) H.submodule = 3} = 15 := by
  rw [natCard_hyperplanes (m := 3) (by simp), Nat.card_zmod]; decide

/-- Concrete evaluation over $\mathbb{F}_2$: in $\mathbb{P}(\mathbb{F}_2^4)$, two distinct
coordinate points span a line contained in exactly $3$ projective planes. -/
theorem natCard_hyperplanes_mem_pair_fin_four_zmod_two :
    ∃ P Q : ℙ (ZMod 2) (Fin 4 → ZMod 2), P ≠ Q ∧
      Nat.card
        {H : Subspace (ZMod 2) (Fin 4 → ZMod 2) //
          Module.finrank (ZMod 2) H.submodule = 3 ∧ P ∈ H ∧ Q ∈ H} = 3 := by
  refine ⟨Projectivization.mk (ZMod 2) (Pi.single 0 1) (single_ne_zero_zmod 0),
    Projectivization.mk (ZMod 2) (Pi.single 1 1) (single_ne_zero_zmod 1),
    mk_single_zero_ne_one_zmod, ?_⟩
  rw [natCard_hyperplanes_mem_pair (m := 3) (by simp) mk_single_zero_ne_one_zmod, Nat.card_zmod]
  decide

/-- Concrete evaluation over $\mathbb{F}_3$: the projective plane
$\mathbb{P}(\mathbb{F}_3^3)$ contains $13$ projective lines. -/
theorem natCard_hyperplanes_fin_three_zmod_three :
    Nat.card
      {H : Subspace (ZMod 3) (Fin 3 → ZMod 3) //
        Module.finrank (ZMod 3) H.submodule = 2} = 13 := by
  rw [natCard_hyperplanes (m := 2) (by simp), Nat.card_zmod]; decide

/-- Concrete evaluation over $\mathbb{F}_3$: in the projective plane
$\mathbb{P}(\mathbb{F}_3^3)$, every point lies on exactly $4$ projective lines. -/
theorem natCard_hyperplanes_mem_fin_three_zmod_three (P : ℙ (ZMod 3) (Fin 3 → ZMod 3)) :
    Nat.card
      {H : Subspace (ZMod 3) (Fin 3 → ZMod 3) //
        Module.finrank (ZMod 3) H.submodule = 2 ∧ P ∈ H} = 4 := by
  rw [natCard_hyperplanes_mem (m := 2) (by simp) P, Nat.card_zmod]; decide

/-- Concrete evaluation over $\mathbb{F}_3$: in the projective plane
$\mathbb{P}(\mathbb{F}_3^3)$, two distinct coordinate points lie on a unique projective line. -/
theorem natCard_hyperplanes_mem_pair_fin_three_zmod_three :
    ∃ P Q : ℙ (ZMod 3) (Fin 3 → ZMod 3), P ≠ Q ∧
      Nat.card
        {H : Subspace (ZMod 3) (Fin 3 → ZMod 3) //
          Module.finrank (ZMod 3) H.submodule = 2 ∧ P ∈ H ∧ Q ∈ H} = 1 := by
  refine ⟨Projectivization.mk (ZMod 3) (Pi.single 0 1) (single_ne_zero_zmod 0),
    Projectivization.mk (ZMod 3) (Pi.single 1 1) (single_ne_zero_zmod 1),
    mk_single_zero_ne_one_zmod, ?_⟩
  rw [natCard_hyperplanes_mem_pair (m := 2) (by simp) mk_single_zero_ne_one_zmod, Nat.card_zmod]
  decide

end Subspace

end Projectivization
