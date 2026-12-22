module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Subspace Complements, Basis Extensions, and Range Basis Lifts

This module develops lifted range bases, complementary submodule bases, singleton line bases,
chosen subspace complements, adapted finite-dimensional basis extensions, quotient preimage planes,
and finite-dimensional range splittings across semirings, rings, domains, and division rings:

1. **Preimage lifts and lifted range bases over a semiring**
:
   preimage range lifts `LinearMap.liftRange`
   (`LinearMap.liftRange_def`, `LinearMap.apply_liftRange`), linear independence and kernel
   disjointness (`LinearIndependent.comp_liftRange`, `LinearIndependent.liftRange`,
   `LinearIndependent.disjoint_span_range_liftRange_ker`), and induced lifted range bases
   `LinearIndependent.liftRangeBasis` (`LinearIndependent.liftRangeBasis_def`,
   `LinearIndependent.liftRangeBasis_apply`, `LinearIndependent.subtype_apply_liftRangeBasis`,
   `LinearIndependent.repr_liftRangeBasis_apply`).
2. **Disjoint sums, complementary basis coordinates, and kernel criteria over a ring**
:
   disjoint linear-independence sums (`Disjoint.linearIndependent_sum`), complementary submodule
   basis extensions `Module.Basis.extendBasis` (`Module.Basis.extendBasis_def`,
   `Module.Basis.map_prodEquivOfIsCompl_symm_extendBasis`, `Module.Basis.repr_extendBasis`,
   `Module.Basis.extendBasis_apply_inl`, `Module.Basis.extendBasis_apply_inr`,
   `Module.Basis.repr_extendBasis_inl`, `Module.Basis.repr_extendBasis_inr`), and kernel and
   quotient linear-independence equivalences (`LinearMap.linearIndependent_comp_iff`,
   `Submodule.linearIndependent_mkQ_comp_of_disjoint`, `Submodule.linearIndependent_mkQ_comp_iff`).
3. **Singleton line bases over a domain** (
 ): canonical `Fin 1`-indexed line bases
   `Module.Basis.spanSingletonFinOne` (`Module.Basis.spanSingletonFinOne_def`,
   `Module.Basis.coe_spanSingletonFinOne_zero`, `Module.Basis.repr_spanSingletonFinOne_self`).
4. **Division-ring complements, adapted finite-dimensional extensions, quotient preimage planes,
   and finite range lifts** (
 ): chosen subspace complements
   `Submodule.complement`
   (`Submodule.isCompl_complement`, `Submodule.finrank_add_finrank_complement`,
   `Submodule.add_finrank_complement_of_basis`), adapted basis extensions `Submodule.extendBasis`
   (`Submodule.extendBasis_def`, `Submodule.extendBasis_castLE`, `Submodule.extendBasis_natAdd`,
   `Submodule.span_image_extendBasis_castLE`), $2$-dimensional quotient preimage planes
   (`Submodule.finrank_comap_mkQ_span_singleton`,
   `Submodule.exists_subspace_finrank_two_of_span_singleton`), finite range basis lifts
   `LinearMap.liftRangeBasis` (`LinearMap.liftRangeBasis_def`, `LinearMap.apply_liftRangeBasis`,
   `LinearMap.linearIndependent_comp_liftRangeBasis`, `LinearMap.linearIndependent_liftRangeBasis`,
   `LinearMap.disjoint_span_range_liftRangeBasis_ker`, `LinearMap.map_span_range_liftRangeBasis`,
   `LinearMap.isCompl_ker_span_range_liftRangeBasis`,
   `LinearMap.finrank_span_range_liftRangeBasis`), and concrete positive and negative witnesses on
   `Fin 2 → ℚ` and `Fin 3 → ℚ`.

## Main declarations

* `LinearMap.liftRange`, `LinearIndependent.liftRangeBasis`: preimage lift in $U$ of an indexed
  family in $\mathrm{im}\,f$ and the induced $R$-basis of its span over a semiring $R$.
* `Disjoint.linearIndependent_sum`, `Module.Basis.extendBasis`,
  `LinearMap.linearIndependent_comp_iff`, `Submodule.linearIndependent_mkQ_comp_iff`: disjoint
  direct-sum linear independence, $(\iota_1 \oplus \iota_2)$-indexed complementary submodule basis
  extensions, and two-way kernel/quotient linear-independence criteria over a ring $R$.
* `Module.Basis.spanSingletonFinOne`: canonical `Fin 1`-indexed singleton basis of $R \cdot w$ for
  $w \ne 0$ in a torsion-free module over a domain $R$.
* `Submodule.complement`, `Submodule.extendBasis`, `Submodule.span_image_extendBasis_castLE`:
  chosen complementary subspace of $p \le V$ over a division ring $k$, adapted finite-dimensional
  basis extension, and initial-segment span recovery of $p$.
* `Submodule.finrank_comap_mkQ_span_singleton`,
  `Submodule.exists_subspace_finrank_two_of_span_singleton`: $2$-dimensional quotient preimage
  planes over cyclic lines in $W / (k \cdot w)$.
* `LinearMap.liftRangeBasis`, `LinearMap.isCompl_ker_span_range_liftRangeBasis`,
  `LinearMap.finrank_span_range_liftRangeBasis`: preimages in $U$ of `Module.finBasis` on
  `LinearMap.range` over a division ring $k$ and the resulting complementary splitting of $\ker f$.
* `LinearMap.isCompl_ker_span_range_liftRangeBasis_fst_rat`,
  `Submodule.linearIndependent_mkQ_comp_rat_fin_three`,
  `Submodule.not_linearIndependent_mkQ_comp_rat_fin_three`,
  `Submodule.exists_subspace_finrank_two_rat_fin_three`: concrete positive and negative witnesses on
  `Fin 2 → ℚ` and `Fin 3 → ℚ`.
-/

@[expose] public section

section Semiring

open Module

variable {R U W ι : Type*} [Semiring R]
variable [AddCommMonoid U] [Module R U] [AddCommMonoid W] [Module R W]

namespace LinearMap

/-- Over a semiring $R$, `LinearMap.liftRange` chooses preimages in $U$ of an indexed family
$v : \iota \to \mathrm{im}\,f$ along an $R$-linear map $f : U \to W$. -/
noncomputable def liftRange (f : U →ₗ[R] W) (v : ι → LinearMap.range f) (i : ι) : U :=
  (v i).property.choose

/-- Definitional unfolding of `LinearMap.liftRange` at index $i \in \iota$. -/
theorem liftRange_def (f : U →ₗ[R] W) (v : ι → LinearMap.range f) (i : ι) :
    f.liftRange v i = (v i).property.choose :=
  rfl

/-- Over a semiring $R$, applying an $R$-linear map $f : U \to W$ to the $i$-th vector of
`LinearMap.liftRange` recovers $v_i \in W$. -/
@[simp, grind =]
theorem apply_liftRange (f : U →ₗ[R] W) (v : ι → LinearMap.range f) (i : ι) :
    f (f.liftRange v i) = (v i : W) :=
  (v i).property.choose_spec

end LinearMap

namespace LinearIndependent

/-- Over a semiring $R$, if $v : \iota \to \mathrm{im}\,f$ is $R$-linearly independent along an
$R$-linear map $f : U \to W$, then composing $f$ with `LinearMap.liftRange` gives an $R$-linearly
independent family in $W$. -/
theorem comp_liftRange {f : U →ₗ[R] W} {v : ι → LinearMap.range f}
    (hv : LinearIndependent R v) :
    LinearIndependent R (f ∘ f.liftRange v) := by
  have heq : f ∘ f.liftRange v = (LinearMap.range f).subtype ∘ v := by
    ext i
    exact f.apply_liftRange v i
  rw [heq]
  exact hv.map_injOn (LinearMap.range f).subtype (LinearMap.range f).injective_subtype.injOn

/-- Over a semiring $R$, if $v : \iota \to \mathrm{im}\,f$ is $R$-linearly independent along an
$R$-linear map $f : U \to W$, then its preimage family `LinearMap.liftRange` is $R$-linearly
independent in $U$. -/
theorem liftRange {f : U →ₗ[R] W} {v : ι → LinearMap.range f}
    (hv : LinearIndependent R v) :
    LinearIndependent R (f.liftRange v) :=
  hv.comp_liftRange.of_comp f

/-- Over a semiring $R$, if $v : \iota \to \mathrm{im}\,f$ is $R$-linearly independent along an
$R$-linear map $f : U \to W$, then the $R$-span of `LinearMap.liftRange` in $U$ is disjoint from
$\ker f$. -/
theorem disjoint_span_range_liftRange_ker {f : U →ₗ[R] W} {v : ι → LinearMap.range f}
    (hv : LinearIndependent R v) :
    Disjoint (Submodule.span R (Set.range (f.liftRange v))) (LinearMap.ker f) :=
  Submodule.range_ker_disjoint hv.comp_liftRange

/-- Over a semiring $R$, given an $R$-linear map $f : U \to W$ and an $R$-linearly independent
family $v : \iota \to \mathrm{im}\,f$, `LinearIndependent.liftRangeBasis` is the induced
$\iota$-indexed $R$-basis of the span $\mathrm{span}_R\{\tilde{v}_i \mid i \in \iota\} \le U$ of
`LinearMap.liftRange`. -/
noncomputable def liftRangeBasis {f : U →ₗ[R] W} {v : ι → LinearMap.range f}
    (hv : LinearIndependent R v) :
    Basis ι R ↥(Submodule.span R (Set.range (f.liftRange v))) :=
  Basis.span hv.liftRange

/-- Definitional unfolding of `LinearIndependent.liftRangeBasis` as `Module.Basis.span` applied to
`LinearIndependent.liftRange`. -/
theorem liftRangeBasis_def {f : U →ₗ[R] W} {v : ι → LinearMap.range f}
    (hv : LinearIndependent R v) :
    hv.liftRangeBasis = Basis.span hv.liftRange :=
  rfl

/-- Over a semiring $R$, for an $R$-linear map $f : U \to W$ and an $R$-linearly independent family
$v : \iota \to \mathrm{im}\,f$, `LinearIndependent.liftRangeBasis` evaluates at $i \in \iota$ to
the $i$-th vector of `LinearMap.liftRange` in its span. -/
@[simp, grind =]
theorem liftRangeBasis_apply {f : U →ₗ[R] W} {v : ι → LinearMap.range f}
    (hv : LinearIndependent R v) (i : ι) :
    hv.liftRangeBasis i = ⟨f.liftRange v i, Submodule.subset_span (Set.mem_range_self i)⟩ :=
  Basis.span_apply hv.liftRange i

/-- Over a semiring $R$, for an $R$-linear map $f : U \to W$ and an $R$-linearly independent family
$v : \iota \to \mathrm{im}\,f$, the underlying vector in $U$ of the $i$-th vector of
`LinearIndependent.liftRangeBasis` equals the $i$-th vector of `LinearMap.liftRange`. -/
theorem subtype_apply_liftRangeBasis {f : U →ₗ[R] W} {v : ι → LinearMap.range f}
    (hv : LinearIndependent R v) (i : ι) :
    (Submodule.span R (Set.range (f.liftRange v))).subtype (hv.liftRangeBasis i) =
      f.liftRange v i := by
  simp

/-- Over a semiring $R$, for an $R$-linear map $f : U \to W$ and an $R$-linearly independent family
$v : \iota \to \mathrm{im}\,f$, the coordinate representation of the $i$-th lifted vector along
`LinearIndependent.liftRangeBasis` is `Finsupp.single` at $i$ with value $1$. -/
@[simp, grind =]
theorem repr_liftRangeBasis_apply {f : U →ₗ[R] W} {v : ι → LinearMap.range f}
    (hv : LinearIndependent R v) (i : ι)
    (hi : f.liftRange v i ∈ Submodule.span R (Set.range (f.liftRange v)) :=
      Submodule.subset_span (Set.mem_range_self i)) :
    hv.liftRangeBasis.repr ⟨f.liftRange v i, hi⟩ = Finsupp.single i 1 :=
  Basis.span_repr_eq_single hv.liftRange i hi

end LinearIndependent

end Semiring

section Ring

open Module

variable {R U V W ι ι₁ ι₂ : Type*} [Ring R]
variable [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- If $p, q \le V$ are disjoint submodules over a ring $R$ and $v_1 : \iota_1 \to p$,
$v_2 : \iota_2 \to q$ are linearly independent families, then their sum elimination into $V$ is
linearly independent over $R$. -/
theorem Disjoint.linearIndependent_sum {p q : Submodule R V} (hd : Disjoint p q)
    {v₁ : ι₁ → p} {v₂ : ι₂ → q} (hv₁ : LinearIndependent R v₁) (hv₂ : LinearIndependent R v₂) :
    LinearIndependent R (Sum.elim (p.subtype ∘ v₁) (q.subtype ∘ v₂)) := by
  refine LinearIndependent.sum_type (hv₁.map' p.subtype p.ker_subtype)
    (hv₂.map' q.subtype q.ker_subtype) (hd.mono ?_ ?_)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (v₁ i).property
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (v₂ j).property

namespace Module.Basis

/-- Given complementary submodules $p, q \le V$ over a ring $R$ and bases $b_1$ of $p$ and $b_2$
of $q$, `Module.Basis.extendBasis` is the induced $(\iota_1 \oplus \iota_2)$-indexed basis of
$V$. -/
noncomputable def extendBasis {p q : Submodule R V} (h : IsCompl p q)
    (b₁ : Basis ι₁ R p) (b₂ : Basis ι₂ R q) : Basis (ι₁ ⊕ ι₂) R V :=
  (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl p q h)

/-- Definitional unfolding of `Module.Basis.extendBasis` as the transport of `Module.Basis.prod`
along `Submodule.prodEquivOfIsCompl`. -/
theorem extendBasis_def {p q : Submodule R V} (h : IsCompl p q)
    (b₁ : Basis ι₁ R p) (b₂ : Basis ι₂ R q) :
    extendBasis h b₁ b₂ = (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl p q h) :=
  rfl

/-- Transporting `Module.Basis.extendBasis` along the inverse direct-sum isomorphism
`Submodule.prodEquivOfIsCompl` recovers the product basis `Module.Basis.prod` on $p \times q$. -/
theorem map_prodEquivOfIsCompl_symm_extendBasis {p q : Submodule R V} (h : IsCompl p q)
    (b₁ : Basis ι₁ R p) (b₂ : Basis ι₂ R q) :
    (extendBasis h b₁ b₂).map (Submodule.prodEquivOfIsCompl p q h).symm = b₁.prod b₂ := by
  ext i : 1
  simp [extendBasis]

/-- The coordinate isomorphism of `Module.Basis.extendBasis` factors as the inverse direct-sum
decomposition `Submodule.prodEquivOfIsCompl` followed by the product basis coordinate map of
`Module.Basis.prod`. -/
theorem repr_extendBasis {p q : Submodule R V} (h : IsCompl p q)
    (b₁ : Basis ι₁ R p) (b₂ : Basis ι₂ R q) :
    (extendBasis h b₁ b₂).repr =
      (Submodule.prodEquivOfIsCompl p q h).symm.trans (b₁.prod b₂).repr :=
  rfl

/-- Over a ring $R$, given complementary submodules $p, q \le V$ with bases $b_1$ of $p$ and $b_2$
of $q$, `Module.Basis.extendBasis` evaluates on a left index `Sum.inl` to $b_1(i)$ in $V$. -/
@[simp, grind =]
theorem extendBasis_apply_inl {p q : Submodule R V} (h : IsCompl p q)
    (b₁ : Basis ι₁ R p) (b₂ : Basis ι₂ R q) (i : ι₁) :
    extendBasis h b₁ b₂ (Sum.inl i) = b₁ i := by
  simp [extendBasis]

/-- Over a ring $R$, given complementary submodules $p, q \le V$ with bases $b_1$ of $p$ and $b_2$
of $q$, `Module.Basis.extendBasis` evaluates on a right index `Sum.inr` to $b_2(j)$ in $V$. -/
@[simp, grind =]
theorem extendBasis_apply_inr {p q : Submodule R V} (h : IsCompl p q)
    (b₁ : Basis ι₁ R p) (b₂ : Basis ι₂ R q) (j : ι₂) :
    extendBasis h b₁ b₂ (Sum.inr j) = b₂ j := by
  simp [extendBasis]

/-- Over a ring $R$, given complementary submodules $p, q \le V$ with bases $b_1$ of $p$ and $b_2$
of $q$, the coordinate of $v \in V$ at `Sum.inl` along `Module.Basis.extendBasis` equals the
$i$-th $b_1$-coordinate of the $p$-component of $v$. -/
@[simp, grind =]
theorem repr_extendBasis_inl {p q : Submodule R V} (h : IsCompl p q)
    (b₁ : Basis ι₁ R p) (b₂ : Basis ι₂ R q) (v : V) (i : ι₁) :
    (extendBasis h b₁ b₂).repr v (Sum.inl i) =
      b₁.repr ((Submodule.prodEquivOfIsCompl p q h).symm v).1 i := by
  simp [extendBasis]

/-- Over a ring $R$, given complementary submodules $p, q \le V$ with bases $b_1$ of $p$ and $b_2$
of $q$, the coordinate of $v \in V$ at `Sum.inr` along `Module.Basis.extendBasis` equals the
$j$-th $b_2$-coordinate of the $q$-component of $v$. -/
@[simp, grind =]
theorem repr_extendBasis_inr {p q : Submodule R V} (h : IsCompl p q)
    (b₁ : Basis ι₁ R p) (b₂ : Basis ι₂ R q) (v : V) (j : ι₂) :
    (extendBasis h b₁ b₂).repr v (Sum.inr j) =
      b₂.repr ((Submodule.prodEquivOfIsCompl p q h).symm v).2 j := by
  simp [extendBasis]

end Module.Basis

namespace LinearMap

/-- Over a ring $R$, for an $R$-linear map $f : U \to W$ and a family $v : \iota \to U$, the
composite family $f \circ v$ is $R$-linearly independent if and only if $v$ is $R$-linearly
independent and the $R$-span of $v$ is disjoint from $\ker f$. -/
theorem linearIndependent_comp_iff (f : U →ₗ[R] W) (v : ι → U) :
    LinearIndependent R (f ∘ v) ↔
      LinearIndependent R v ∧ Disjoint (Submodule.span R (Set.range v)) (LinearMap.ker f) :=
  ⟨fun hv ↦ ⟨hv.of_comp f, Submodule.range_ker_disjoint hv⟩, fun ⟨hv, hd⟩ ↦ hv.map hd⟩

end LinearMap

namespace Submodule

/-- Over a ring $R$, if an $R$-linearly independent family $v : \iota \to U$ spans a submodule
disjoint from $p \le U$, then the projected family along `Submodule.mkQ` is $R$-linearly
independent in $U / p$. -/
theorem linearIndependent_mkQ_comp_of_disjoint (p : Submodule R U) (v : ι → U)
    (hv : LinearIndependent R v) (hd : Disjoint p (Submodule.span R (Set.range v))) :
    LinearIndependent R (p.mkQ ∘ v) :=
  hv.map (by rwa [Submodule.ker_mkQ, disjoint_comm])

/-- Over a ring $R$, for a submodule $p \le U$ with quotient projection `Submodule.mkQ` and a
family $v : \iota \to U$, the projected family $\pi_p \circ v$ is $R$-linearly independent in
$U / p$ if and only if $v$ is $R$-linearly independent in $U$ and $p$ is disjoint from the
$R$-span of $v$. -/
theorem linearIndependent_mkQ_comp_iff (p : Submodule R U) (v : ι → U) :
    LinearIndependent R (p.mkQ ∘ v) ↔
      LinearIndependent R v ∧ Disjoint p (Submodule.span R (Set.range v)) := by
  rw [LinearMap.linearIndependent_comp_iff, Submodule.ker_mkQ, disjoint_comm]

end Submodule

end Ring

section Domain

open Module

namespace Module.Basis

variable (R : Type*) [Ring R] [IsDomain R] {W : Type*} [AddCommGroup W] [Module R W]
variable [Module.IsTorsionFree R W]

/-- Given a nonzero element $w \in W$ in a torsion-free left $R$-module $W$ over a domain $R$,
`Module.Basis.spanSingletonFinOne` is the canonical singleton basis of the cyclic submodule
$R \cdot w \le W$ sending $0$ to $w$. -/
noncomputable def spanSingletonFinOne {w : W} (hw : w ≠ 0) :
    Basis (Fin 1) R ↥(R ∙ w) :=
  (Basis.singleton (Fin 1) R).map (LinearEquiv.toSpanNonzeroSingleton R W w hw)

/-- Definitional unfolding of `Module.Basis.spanSingletonFinOne` as the transport of
`Module.Basis.singleton` along `LinearEquiv.toSpanNonzeroSingleton`. -/
theorem spanSingletonFinOne_def {w : W} (hw : w ≠ 0) :
    spanSingletonFinOne R hw =
      (Basis.singleton (Fin 1) R).map (LinearEquiv.toSpanNonzeroSingleton R W w hw) :=
  rfl

/-- Given a nonzero element $w \in W$ in a torsion-free left $R$-module $W$ over a domain $R$,
`Module.Basis.spanSingletonFinOne` evaluates at $0$ to $w$. -/
@[simp, grind =]
theorem coe_spanSingletonFinOne_zero {w : W} (hw : w ≠ 0) :
    (spanSingletonFinOne R hw 0 : W) = w := by
  simp [spanSingletonFinOne]

/-- Given a nonzero element $w \in W$ in a torsion-free left $R$-module $W$ over a domain $R$,
the coordinate of $w \in R \cdot w$ at $0$ along `Module.Basis.spanSingletonFinOne` is $1$. -/
@[simp, grind =]
theorem repr_spanSingletonFinOne_self {w : W} (hw : w ≠ 0) :
    (spanSingletonFinOne R hw).repr ⟨w, Submodule.mem_span_singleton_self w⟩ 0 = 1 := by
  have h0 : (⟨w, Submodule.mem_span_singleton_self w⟩ : ↥(R ∙ w)) = spanSingletonFinOne R hw 0 := by
    ext
    simp
  rw [h0, Basis.repr_self, Finsupp.single_eq_same]

end Module.Basis

end Domain

section DivisionRing

open Module

variable {k U V W : Type*} [DivisionRing k]
variable [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

namespace Submodule

/-- Chosen complementary subspace of a subspace $p \le V$ over a division ring $k$. -/
noncomputable def complement (p : Submodule k V) : Submodule k V :=
  (Submodule.exists_isCompl p).choose

/-- Every subspace $p \le V$ of a vector space $V$ over a division ring $k$ is complementary in
$V$ to `Submodule.complement`. -/
theorem isCompl_complement (p : Submodule k V) : IsCompl p p.complement :=
  (Submodule.exists_isCompl p).choose_spec

/-- For any subspace $p \le V$ of a finite-dimensional vector space $V$ over a division ring $k$,
the dimensions of $p$ and its chosen complement `Submodule.complement` sum to $\dim_k V$. -/
theorem finrank_add_finrank_complement [FiniteDimensional k V] (p : Submodule k V) :
    finrank k p + finrank k p.complement = finrank k V :=
  Submodule.finrank_add_eq_of_isCompl p.isCompl_complement

/-- If a subspace $p \le V$ of a finite-dimensional vector space $V$ over a division ring $k$ has
an $n$-element basis, then $n$ plus the dimension of `Submodule.complement` equals $\dim_k V$. -/
theorem add_finrank_complement_of_basis [FiniteDimensional k V] {n : ℕ}
    (p : Submodule k V) (b : Basis (Fin n) k p) :
    n + finrank k p.complement = finrank k V := by
  rw [← p.finrank_add_finrank_complement, finrank_eq_card_basis b, Fintype.card_fin]

/-- Extension of an $n$-element basis $b$ of a subspace $p \le V$ to a finite-dimensional basis
of the ambient space $V$ over a division ring $k$. -/
noncomputable def extendBasis [FiniteDimensional k V] {n : ℕ}
    (p : Submodule k V) (b : Basis (Fin n) k p) :
    Basis (Fin (finrank k V)) k V :=
  (Module.Basis.extendBasis p.isCompl_complement b (finBasis k p.complement)).reindex
    (finSumFinEquiv.trans (finCongr (p.add_finrank_complement_of_basis b)))

/-- Definitional unfolding of `Submodule.extendBasis` as the reindexed complementary sum basis of
$b$ with `Module.finBasis` on `Submodule.complement`. -/
theorem extendBasis_def [FiniteDimensional k V] {n : ℕ}
    (p : Submodule k V) (b : Basis (Fin n) k p) :
    p.extendBasis b =
      (Module.Basis.extendBasis p.isCompl_complement b (finBasis k p.complement)).reindex
        (finSumFinEquiv.trans (finCongr (p.add_finrank_complement_of_basis b))) :=
  rfl

/-- Given an $n$-element basis $b$ of a subspace $p \le V$ of a finite-dimensional vector space
$V$ over a division ring $k$, `Submodule.extendBasis` agrees with $b$ on the first $n$ indices. -/
@[simp, grind =]
theorem extendBasis_castLE [FiniteDimensional k V] {n : ℕ}
    (p : Submodule k V) (b : Basis (Fin n) k p) (h : n ≤ finrank k V) (i : Fin n) :
    p.extendBasis b (Fin.castLE h i) = b i := by
  have hcast : Fin.castLE h i =
      (finSumFinEquiv.trans (finCongr (p.add_finrank_complement_of_basis b))) (Sum.inl i) := by
    ext
    simp
  rw [hcast, Submodule.extendBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  simp

/-- Given an $n$-element basis $b$ of a subspace $p \le V$ of a finite-dimensional vector space
$V$ over a division ring $k$, `Submodule.extendBasis` agrees on indices shifted by $n$ with the
canonical basis `Module.finBasis` of the chosen complement. -/
@[simp, grind =]
theorem extendBasis_natAdd [FiniteDimensional k V] {n : ℕ}
    (p : Submodule k V) (b : Basis (Fin n) k p)
    (h : n + finrank k p.complement = finrank k V) (j : Fin (finrank k p.complement)) :
    p.extendBasis b (Fin.cast h (Fin.natAdd n j)) = finBasis k p.complement j := by
  have hcast : Fin.cast h (Fin.natAdd n j) =
      (finSumFinEquiv.trans (finCongr (p.add_finrank_complement_of_basis b))) (Sum.inr j) := by
    ext
    simp
  rw [hcast, Submodule.extendBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  simp

/-- Given an $n$-element basis $b$ of a subspace $p \le V$ of a finite-dimensional vector space
$V$ over a division ring $k$, the $k$-span of the first $n$ vectors of `Submodule.extendBasis`
equals $p$. -/
theorem span_image_extendBasis_castLE [FiniteDimensional k V] {n : ℕ}
    (p : Submodule k V) (b : Basis (Fin n) k p) (h : n ≤ finrank k V) :
    Submodule.span k (p.extendBasis b '' Set.range (Fin.castLE h)) = p := by
  rw [← Set.range_comp]
  have heq : p.extendBasis b ∘ Fin.castLE h = p.subtype ∘ b := by
    ext i
    exact p.extendBasis_castLE b h i
  rw [heq, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- Given a nonzero vector $w \in W$ and a nonzero quotient class $q \in W / (k \cdot w)$ over a
division ring $k$, the preimage of $k \cdot q$ under the quotient projection
$\pi : W \twoheadrightarrow W / (k \cdot w)$ has dimension $2$. -/
theorem finrank_comap_mkQ_span_singleton {w : W} (hw : w ≠ 0)
    {q : W ⧸ (k ∙ w)} (hq : q ≠ 0) :
    finrank k ↥((k ∙ q).comap (k ∙ w).mkQ) = 2 := by
  let p : Submodule k W := (k ∙ q).comap (k ∙ w).mkQ
  have hwp : k ∙ w ≤ p :=
    le_trans (Submodule.ker_mkQ (k ∙ w)).ge (Submodule.comap_mono bot_le)
  have hquot : (p ⧸ (k ∙ w).comap p.subtype) ≃ₗ[k] ↥(k ∙ q) := by
    have hrange : LinearMap.range ((k ∙ w).mkQ.comp p.subtype) = k ∙ q := by
      rw [LinearMap.range_comp, Submodule.range_subtype,
        Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)]
    exact Submodule.quotEquivOfEq _ _ (by rw [LinearMap.ker_comp, Submodule.ker_mkQ]) ≪≫ₗ
      ((k ∙ w).mkQ.comp p.subtype).quotKerEquivRange ≪≫ₗ
      LinearEquiv.ofEq _ _ hrange
  have : FiniteDimensional k ↥(k ∙ q) := Module.Finite.span_of_finite k (Set.finite_singleton q)
  have : FiniteDimensional k ↥(LinearMap.ker (k ∙ w).mkQ) := by
    rw [Submodule.ker_mkQ]
    exact Module.Finite.span_of_finite k (Set.finite_singleton w)
  have hsum := Submodule.finrank_quotient_add_finrank ((k ∙ w).comap p.subtype)
  rw [hquot.finrank_eq, (Submodule.comapSubtypeEquivOfLe hwp).finrank_eq,
    finrank_span_singleton hq, finrank_span_singleton hw] at hsum
  exact hsum.symm

/-- Given a nonzero vector $w \in W$ in a finite-dimensional space $W$ over a division ring $k$
with $\dim_k W \ge 2$, any cyclic subspace $k \cdot q_0 \le W / (k \cdot w)$ is contained in the
image of a $2$-dimensional subspace $p \le W$ containing $k \cdot w$. -/
theorem exists_subspace_finrank_two_of_span_singleton [FiniteDimensional k W] {w : W} (hw : w ≠ 0)
    (hW : 2 ≤ finrank k W) (q₀ : W ⧸ (k ∙ w)) :
    ∃ p : Submodule k W, k ∙ w ≤ p ∧ finrank k p = 2 ∧
      k ∙ q₀ ≤ p.map (k ∙ w).mkQ := by
  have hquot : 1 ≤ finrank k (W ⧸ (k ∙ w)) := by
    have h := Submodule.finrank_quotient_add_finrank (k ∙ w)
    rw [finrank_span_singleton hw] at h
    omega
  have hq : ∃ q : W ⧸ (k ∙ w), q ≠ 0 ∧ k ∙ q₀ ≤ k ∙ q := by
    by_cases hq₀ : q₀ = 0
    · subst hq₀
      have htop : (⊤ : Submodule k (W ⧸ (k ∙ w))) ≠ ⊥ := by
        intro hbot
        have h0 : finrank k (W ⧸ (k ∙ w)) = 0 := by
          rw [← finrank_top, hbot, finrank_bot]
        omega
      obtain ⟨q, -, hq⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop
      exact ⟨q, hq, by simp⟩
    · exact ⟨q₀, hq₀, le_rfl⟩
  rcases hq with ⟨q, hq, hle⟩
  refine ⟨(k ∙ q).comap (k ∙ w).mkQ,
    le_trans (Submodule.ker_mkQ (k ∙ w)).ge (Submodule.comap_mono bot_le),
    finrank_comap_mkQ_span_singleton hw hq, ?_⟩
  rw [Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)]
  exact hle

end Submodule

namespace LinearMap

/-- Given a $k$-linear map $f : U \to W$ over a division ring $k$ with finite-dimensional image
$\mathrm{im}\,f$, `LinearMap.liftRangeBasis` is a family of preimages in $U$ of the canonical
finite basis `Module.finBasis` of $\mathrm{im}\,f$. -/
noncomputable def liftRangeBasis (f : U →ₗ[k] W) [FiniteDimensional k (LinearMap.range f)] :
    Fin (finrank k (LinearMap.range f)) → U :=
  f.liftRange (finBasis k (LinearMap.range f))

/-- Definitional unfolding of `LinearMap.liftRangeBasis` as `LinearMap.liftRange` applied to
`Module.finBasis` on `LinearMap.range`. -/
theorem liftRangeBasis_def (f : U →ₗ[k] W) [FiniteDimensional k (LinearMap.range f)] :
    f.liftRangeBasis = f.liftRange (finBasis k (LinearMap.range f)) :=
  rfl

/-- For a $k$-linear map $f : U \to W$ over a division ring $k$ with finite-dimensional image
$\mathrm{im}\,f$, applying $f$ to the $j$-th vector of `LinearMap.liftRangeBasis` recovers the
$j$-th vector of `Module.finBasis` of $\mathrm{im}\,f$ in $W$. -/
@[simp, grind =]
theorem apply_liftRangeBasis (f : U →ₗ[k] W) [FiniteDimensional k (LinearMap.range f)]
    (j : Fin (finrank k (LinearMap.range f))) :
    f (f.liftRangeBasis j) = (finBasis k (LinearMap.range f) j : W) :=
  f.apply_liftRange (finBasis k (LinearMap.range f)) j

/-- For a $k$-linear map $f : U \to W$ over a division ring $k$ with finite-dimensional image
$\mathrm{im}\,f$, composing $f$ with `LinearMap.liftRangeBasis` gives a $k$-linearly independent
family in $W$. -/
theorem linearIndependent_comp_liftRangeBasis (f : U →ₗ[k] W)
    [FiniteDimensional k (LinearMap.range f)] :
    LinearIndependent k (f ∘ f.liftRangeBasis) :=
  (finBasis k (LinearMap.range f)).linearIndependent.comp_liftRange

/-- For a $k$-linear map $f : U \to W$ over a division ring $k$ with finite-dimensional image
$\mathrm{im}\,f$, the lifted family `LinearMap.liftRangeBasis` is $k$-linearly independent in
$U$. -/
theorem linearIndependent_liftRangeBasis (f : U →ₗ[k] W)
    [FiniteDimensional k (LinearMap.range f)] :
    LinearIndependent k f.liftRangeBasis :=
  (finBasis k (LinearMap.range f)).linearIndependent.liftRange

/-- For a $k$-linear map $f : U \to W$ over a division ring $k$ with finite-dimensional image
$\mathrm{im}\,f$, the $k$-span of `LinearMap.liftRangeBasis` in $U$ is disjoint from $\ker f$. -/
theorem disjoint_span_range_liftRangeBasis_ker (f : U →ₗ[k] W)
    [FiniteDimensional k (LinearMap.range f)] :
    Disjoint (Submodule.span k (Set.range f.liftRangeBasis)) (LinearMap.ker f) :=
  (finBasis k (LinearMap.range f)).linearIndependent.disjoint_span_range_liftRange_ker

/-- For a $k$-linear map $f : U \to W$ over a division ring $k$ with finite-dimensional image
$\mathrm{im}\,f$, mapping the $k$-span of `LinearMap.liftRangeBasis` under $f$ recovers
$\mathrm{im}\,f$. -/
theorem map_span_range_liftRangeBasis (f : U →ₗ[k] W)
    [FiniteDimensional k (LinearMap.range f)] :
    (Submodule.span k (Set.range f.liftRangeBasis)).map f = LinearMap.range f := by
  rw [Submodule.map_span, ← Set.range_comp]
  have heq : f ∘ f.liftRangeBasis =
      (LinearMap.range f).subtype ∘ finBasis k (LinearMap.range f) := by
    ext j
    exact f.apply_liftRangeBasis j
  rw [heq, Set.range_comp, ← Submodule.map_span, (finBasis k (LinearMap.range f)).span_eq,
    Submodule.map_top, Submodule.range_subtype]

/-- For a $k$-linear map $f : U \to W$ over a division ring $k$ with finite-dimensional image
$\mathrm{im}\,f$, the $k$-span of `LinearMap.liftRangeBasis` in $U$ is complementary to $\ker f$. -/
theorem isCompl_ker_span_range_liftRangeBasis (f : U →ₗ[k] W)
    [FiniteDimensional k (LinearMap.range f)] :
    IsCompl (LinearMap.ker f) (Submodule.span k (Set.range f.liftRangeBasis)) := by
  refine ⟨f.disjoint_span_range_liftRangeBasis_ker.symm, codisjoint_iff.mpr ?_⟩
  rw [Submodule.eq_top_iff']
  intro u
  have hfu : f u ∈ (Submodule.span k (Set.range f.liftRangeBasis)).map f := by
    rw [f.map_span_range_liftRangeBasis]
    exact LinearMap.mem_range_self f u
  rcases Submodule.mem_map.mp hfu with ⟨s, hs, hfs⟩
  have hker : u - s ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, hfs, sub_self]
  simpa only [sub_add_cancel] using Submodule.add_mem_sup hker hs

/-- For a $k$-linear map $f : U \to W$ over a division ring $k$ with finite-dimensional image
$\mathrm{im}\,f$, the $k$-span of `LinearMap.liftRangeBasis` in $U$ has dimension
$\dim_k(\mathrm{im}\,f)$. -/
theorem finrank_span_range_liftRangeBasis (f : U →ₗ[k] W)
    [FiniteDimensional k (LinearMap.range f)] :
    finrank k ↥(Submodule.span k (Set.range f.liftRangeBasis)) =
      finrank k (LinearMap.range f) := by
  rw [finrank_span_eq_card f.linearIndependent_liftRangeBasis, Fintype.card_fin]

end LinearMap

end DivisionRing

section Witnesses

open Module

/-- Concrete positive witness on $\mathbb{Q}^2$ for
`LinearMap.isCompl_ker_span_range_liftRangeBasis` and `LinearMap.finrank_span_range_liftRangeBasis`:
for the first-coordinate projection
$f : \mathbb{Q}^2 \to \mathbb{Q}$, the lifted range basis spans a $1$-dimensional complement to
$\ker f$. -/
theorem LinearMap.isCompl_ker_span_range_liftRangeBasis_fst_rat :
    Nontrivial (Fin 2 → ℚ) ∧
      IsCompl
        (LinearMap.ker (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ))
        (Submodule.span ℚ
          (Set.range (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).liftRangeBasis)) ∧
      finrank ℚ
        ↥(Submodule.span ℚ
          (Set.range (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).liftRangeBasis)) = 1 := by
  let f : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 0
  have hsurj : Function.Surjective f := fun q ↦ ⟨Pi.single 0 q, by simp [f]⟩
  refine ⟨inferInstance, f.isCompl_ker_span_range_liftRangeBasis, ?_⟩
  rw [f.finrank_span_range_liftRangeBasis, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_self]

/-- Concrete positive witness on $\mathbb{Q}^3$ for `Submodule.linearIndependent_mkQ_comp_iff`:
projecting $(e_1, e_2)$ modulo $\mathbb{Q} \cdot e_0$ preserves $\mathbb{Q}$-linear independence
because their span is disjoint from $\mathbb{Q} \cdot e_0$. -/
theorem Submodule.linearIndependent_mkQ_comp_rat_fin_three :
    Nontrivial (Fin 3 → ℚ) ∧
      LinearIndependent ℚ
        (((ℚ ∙ (Pi.single (0 : Fin 3) (1 : ℚ) : Fin 3 → ℚ)).mkQ) ∘
          fun i : Fin 2 ↦ (Pi.single i.succ (1 : ℚ) : Fin 3 → ℚ)) := by
  refine ⟨inferInstance, (Submodule.linearIndependent_mkQ_comp_iff _ _).mpr ⟨?_, ?_⟩⟩
  · convert (Pi.basisFun ℚ (Fin 3)).linearIndependent.comp Fin.succ (Fin.succ_injective 2) with i
    simp [Pi.basisFun_apply]
  · rw [Submodule.disjoint_def]
    intro x hx hspan
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    have h0 : ∀ y ∈ Submodule.span ℚ
        (Set.range fun i : Fin 2 ↦ (Pi.single i.succ (1 : ℚ) : Fin 3 → ℚ)), y 0 = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
        (fun a _ _ ha ↦ by simp [ha]) hy
      rintro _ ⟨i, rfl⟩
      simp
    have hc0 : c = 0 := by simpa using h0 _ hspan
    simp [hc0]

/-- Concrete negative witness on $\mathbb{Q}^3$ showing that disjointness in
`Submodule.linearIndependent_mkQ_comp_iff` is indispensable: the pair $(e_0 + e_1, e_1)$ is
$\mathbb{Q}$-linearly independent in $\mathbb{Q}^3$, yet its span intersects $\mathbb{Q} \cdot e_0$
nontrivially at $(e_0 + e_1) - e_1 = e_0$, so its quotient image in
$\mathbb{Q}^3 / (\mathbb{Q} \cdot e_0)$ is not $\mathbb{Q}$-linearly independent. -/
theorem Submodule.not_linearIndependent_mkQ_comp_rat_fin_three :
    Nontrivial (Fin 3 → ℚ) ∧
      LinearIndependent ℚ
        ![(Pi.single (0 : Fin 3) (1 : ℚ) + Pi.single (1 : Fin 3) (1 : ℚ) : Fin 3 → ℚ),
          Pi.single (1 : Fin 3) (1 : ℚ)] ∧
      ¬ LinearIndependent ℚ
        (((ℚ ∙ (Pi.single (0 : Fin 3) (1 : ℚ) : Fin 3 → ℚ)).mkQ) ∘
          ![(Pi.single (0 : Fin 3) (1 : ℚ) + Pi.single (1 : Fin 3) (1 : ℚ) : Fin 3 → ℚ),
            Pi.single (1 : Fin 3) (1 : ℚ)]) := by
  set e₀ : Fin 3 → ℚ := Pi.single 0 1
  set e₁ : Fin 3 → ℚ := Pi.single 1 1
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congr_fun hst 0
    have h1 := congr_fun hst 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, e₀, e₁,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), mul_one, mul_zero, add_zero] at h0 h1
    exact ⟨h0, by simpa [h0] using h1⟩
  · rw [Submodule.linearIndependent_mkQ_comp_iff]
    rintro ⟨-, hdisj⟩
    have he0_p : e₀ ∈ ℚ ∙ e₀ := Submodule.mem_span_singleton_self e₀
    have he0_span : e₀ ∈ Submodule.span ℚ (Set.range ![e₀ + e₁, e₁]) := by
      have hmem0 : e₀ + e₁ ∈ Submodule.span ℚ (Set.range ![e₀ + e₁, e₁]) :=
        Submodule.subset_span ⟨0, rfl⟩
      have hmem1 : e₁ ∈ Submodule.span ℚ (Set.range ![e₀ + e₁, e₁]) :=
        Submodule.subset_span ⟨1, rfl⟩
      simpa [add_sub_cancel_right] using Submodule.sub_mem _ hmem0 hmem1
    have he0_zero : e₀ = 0 := Submodule.disjoint_def.mp hdisj e₀ he0_p he0_span
    have h10 : (1 : ℚ) = 0 := by simpa [e₀] using congr_fun he0_zero 0
    exact one_ne_zero h10

/-- Concrete non-vacuity witness on $\mathbb{Q}^3$ for
`Submodule.exists_subspace_finrank_two_of_span_singleton`: the line $\mathbb{Q} \cdot e_0$ and the
projected class of $e_1$ span a $2$-dimensional plane in $\mathbb{Q}^3$. -/
theorem Submodule.exists_subspace_finrank_two_rat_fin_three :
    Nontrivial (Fin 3 → ℚ) ∧
      ∃ p : Submodule ℚ (Fin 3 → ℚ),
        ℚ ∙ (Pi.single (0 : Fin 3) (1 : ℚ) : Fin 3 → ℚ) ≤ p ∧
        finrank ℚ p = 2 ∧
        ℚ ∙ (ℚ ∙ (Pi.single (0 : Fin 3) (1 : ℚ) : Fin 3 → ℚ)).mkQ
              (Pi.single (1 : Fin 3) (1 : ℚ)) ≤
          p.map (ℚ ∙ (Pi.single (0 : Fin 3) (1 : ℚ) : Fin 3 → ℚ)).mkQ := by
  have hw : (Pi.single (0 : Fin 3) (1 : ℚ) : Fin 3 → ℚ) ≠ 0 := by
    intro h
    have h10 : (1 : ℚ) = 0 := by simpa using congr_fun h 0
    exact one_ne_zero h10
  have hW : 2 ≤ finrank ℚ (Fin 3 → ℚ) := by
    rw [Module.finrank_fin_fun]
    omega
  exact ⟨inferInstance, Submodule.exists_subspace_finrank_two_of_span_singleton hw hW _⟩

end Witnesses
