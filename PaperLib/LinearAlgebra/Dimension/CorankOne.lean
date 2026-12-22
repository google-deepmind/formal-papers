module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity

import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Cokernel Dimension, Corank-One Linear Maps, and Endomorphism Rank-Nullity

This module establishes the finite-rank cokernel-nullity balance for linear maps between finitely
generated modules over rings satisfying rank-nullity and the strong rank condition, defines the
corank-one predicate `PaperLib.LinearMap.IsCorankOne` ($\dim_K(N / \mathrm{im}\,f) = 1$) for linear
maps over a division ring $K$ without finite-dimensionality assumptions, proves its hyperplane
complementation, functorial invariance, and algebraic transpose characterizations, and deduces the
finite-dimensional nullity-one equivalence, codimension-one range formulas, and concrete positive
and negative witnesses on $K \times K$ and $\mathbb{R} \times \mathbb{R}$.

## Main definitions

* `PaperLib.LinearMap.IsCorankOne`: predicate asserting that a $K$-linear map $f : M \to N$ over
  a division ring $K$ has one-dimensional cokernel ($\dim_K(N / \mathrm{im}\,f) = 1$).

## Main results

* `PaperLib.LinearMap.finrank_quotient_range_add_finrank`,
  `PaperLib.LinearMap.finrank_quotient_range_eq_finrank_ker_of_finrank_eq`,
  `PaperLib.LinearMap.finrank_quotient_range_eq_finrank_ker_of_hasRankNullity`:
  cokernel-nullity dimension balance
  $\mathrm{rank}_R(N / \mathrm{im}\,f) + \mathrm{rank}_R M =
  \mathrm{rank}_R(\ker f) + \mathrm{rank}_R N$ and equality of cokernel rank and nullity for equal
  finite ranks and for endomorphisms.
* `PaperLib.LinearMap.isCorankOne_iff`,
  `PaperLib.LinearMap.IsCorankOne.finrank_quotient_range`, and
  `PaperLib.LinearMap.isCorankOne_iff_rank_quotient_range_eq_one`: characterization of
  `PaperLib.LinearMap.IsCorankOne` via `Module.finrank` and `Module.rank`.
* `PaperLib.Submodule.sup_span_singleton_eq_top_iff_finrank_quotient_eq_one`,
  `PaperLib.LinearMap.isCorankOne_iff_range_sup_span_singleton_eq_top`:
  dimension-free hyperplane complementation criteria $W + K \cdot y = N \iff \dim_K(N / W) = 1$ for
  $y \notin W$ and $\mathrm{im}\,f + K \cdot y = N$ for $y \notin \mathrm{im}\,f$.
* `PaperLib.LinearMap.isCorankOne_comp_iff_of_surjective`,
  `PaperLib.LinearMap.isCorankOne_comp_equiv_iff`,
  `PaperLib.LinearMap.isCorankOne_equiv_comp_iff`,
  `PaperLib.LinearEquiv.isCorankOne_conj_iff`,
  `PaperLib.LinearMap.isCorankOne_iff_finrank_ker_dualMap_eq_one`,
  `PaperLib.LinearMap.isCorankOne_dualMap_iff_finrank_ker_eq_one`:
  invariance under surjective precomposition, linear equivalences, endomorphism conjugation, and
  characterizations via the algebraic transpose $f^*$.
* `PaperLib.LinearMap.isCorankOne_iff_finrank_ker_eq_one_of_finrank_eq`,
  `PaperLib.LinearMap.isCorankOne_iff_finrank_ker_eq_one`,
  `PaperLib.LinearMap.isCorankOne_dualMap_iff`,
  `PaperLib.LinearMap.isCorankOne_inr_comp_snd`,
  `PaperLib.LinearMap.exists_isCorankOne`,
  `PaperLib.LinearMap.exists_not_isCorankOne`,
  `PaperLib.LinearMap.exists_injective_isCorankOne_finsupp_nat`:
  finite-dimensional nullity-one characterizations, range dimension formulas, transpose invariance,
  concrete non-vacuity and non-tautology witnesses, and the infinite-dimensional unilateral right
  shift sharpness witness.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  Ch. II, ISBN 3-540-64243-9.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, 3rd ed., Ch. III,
  doi:10.1007/978-1-4613-0041-0.
* [S. Axler, *Linear Algebra Done Right*][axler2024] (2024), Springer, 4th ed., Ch. 3,
  doi:10.1007/978-3-031-41026-0.
* Xiao-song Peng, Yi Zhang, *Extending structures of Rota-Baxter Lie algebras*, arXiv:2306.15874
  (2023) (source licensed under CC BY 4.0).
-/

public section

section CokerNullityBalance

namespace PaperLib.LinearMap

section Hom

universe w u v

variable {R : Type w} {M : Type u} {N : Type v} [Ring R] [HasRankNullity.{u} R]
  [HasRankNullity.{v} R] [StrongRankCondition R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [AddCommGroup N] [Module R N] [Module.Finite R N]

/-- Over a ring $R$ satisfying rank-nullity on modules in the universes of $M$ and $N$ and the
strong rank condition, every $R$-linear map $f : M \to N$ between finitely generated additive-group
left $R$-modules satisfies
$\mathrm{rank}_R(N / \mathrm{im}\,f) + \mathrm{rank}_R M =
\mathrm{rank}_R(\ker f) + \mathrm{rank}_R N$. -/
theorem finrank_quotient_range_add_finrank (f : M →ₗ[R] N) :
    Module.finrank R (N ⧸ _root_.LinearMap.range f) + Module.finrank R M =
      Module.finrank R (_root_.LinearMap.ker f) + Module.finrank R N := by
  have hq := _root_.Submodule.finrank_quotient_add_finrank (_root_.LinearMap.range f)
  have : HasRankNullity.{u} R := ‹_›
  have hrn := _root_.LinearMap.finrank_range_add_finrank_ker f
  omega

/-- Over a ring $R$ satisfying rank-nullity on modules in the universes of $M$ and $N$ and the
strong rank condition, if $M$ and $N$ are finitely generated additive-group left $R$-modules of
equal finite rank ($\mathrm{rank}_R M = \mathrm{rank}_R N$), then every $R$-linear map
$f : M \to N$ satisfies $\mathrm{rank}_R(N / \mathrm{im}\,f) = \mathrm{rank}_R(\ker f)$. -/
theorem finrank_quotient_range_eq_finrank_ker_of_finrank_eq (f : M →ₗ[R] N)
    (hMN : Module.finrank R M = Module.finrank R N) :
    Module.finrank R (N ⧸ _root_.LinearMap.range f) =
      Module.finrank R (_root_.LinearMap.ker f) := by
  have hbal := @finrank_quotient_range_add_finrank R M N _ ‹_› ‹_› _ _ _ _ _ _ _ f
  omega

end Hom

section End

universe w u

variable {R : Type w} {V : Type u} [Ring R] [HasRankNullity.{u} R] [StrongRankCondition R]
  [AddCommGroup V] [Module R V] [Module.Finite R V]

/-- Over a ring $R$ satisfying rank-nullity on modules in the universe of $V$ and the strong rank
condition, every $R$-linear endomorphism $A : V \to V$ of a finitely generated additive-group left
$R$-module $V$ satisfies $\mathrm{rank}_R(V / \mathrm{im}\,A) = \mathrm{rank}_R(\ker A)$. -/
theorem finrank_quotient_range_eq_finrank_ker_of_hasRankNullity (A : V →ₗ[R] V) :
    Module.finrank R (V ⧸ _root_.LinearMap.range A) =
      Module.finrank R (_root_.LinearMap.ker A) :=
  finrank_quotient_range_eq_finrank_ker_of_finrank_eq A rfl

end End

end PaperLib.LinearMap

end CokerNullityBalance

section CorankOneDef

namespace PaperLib.LinearMap

universe w u v

variable {K : Type w} {M : Type u} {N : Type v} [DivisionRing K] [AddCommMonoid M]
  [AddCommGroup N] [Module K M] [Module K N]

/-- Let $K$ be a division ring, let $M$ be an additive-monoid left $K$-module, and let $N$ be an
additive-group left $K$-vector space. A $K$-linear map $f : M \to N$ has *corank one* if its
cokernel $N / \mathrm{im}\,f$ has finite $K$-dimension equal to $1$. -/
def IsCorankOne (f : M →ₗ[K] N) : Prop :=
  Module.finrank K (N ⧸ _root_.LinearMap.range f) = 1

/-- Unfolding equivalence characterizing `PaperLib.LinearMap.IsCorankOne` as
$\dim_K(N / \mathrm{im}\,f) = 1$. -/
@[simp low, grind =]
theorem isCorankOne_iff (f : M →ₗ[K] N) :
    IsCorankOne f ↔ Module.finrank K (N ⧸ _root_.LinearMap.range f) = 1 :=
  Iff.rfl

/-- If a $K$-linear map $f : M \to N$ over a division ring $K$ has corank one, then
$\dim_K(N / \mathrm{im}\,f) = 1$. -/
theorem IsCorankOne.finrank_quotient_range {f : M →ₗ[K] N} (hf : IsCorankOne f) :
    Module.finrank K (N ⧸ _root_.LinearMap.range f) = 1 :=
  hf

/-- Over a division ring $K$, a $K$-linear map $f : M \to N$ has corank one if and only if the
cardinal rank $\mathrm{rk}_K(N / \mathrm{im}\,f)$ equals $1$. -/
theorem isCorankOne_iff_rank_quotient_range_eq_one (f : M →ₗ[K] N) :
    IsCorankOne f ↔ Module.rank K (N ⧸ _root_.LinearMap.range f) = 1 :=
  (isCorankOne_iff f).trans Module.rank_eq_one_iff_finrank_eq_one.symm

end PaperLib.LinearMap

end CorankOneDef

section CorankOneProperties

namespace PaperLib.Submodule

universe w v

variable {K : Type w} {N : Type v} [DivisionRing K] [AddCommGroup N] [Module K N]

/-- Over a division ring $K$ (without any finite-dimensionality assumption on $N$), for any
subspace $W \le N$ and any vector $y \in N \setminus W$, the hyperplane sum $W + K \cdot y$ equals
the whole space $N$ if and only if $\dim_K(N / W) = 1$. -/
theorem sup_span_singleton_eq_top_iff_finrank_quotient_eq_one {W : _root_.Submodule K N} {y : N}
    (hy : y ∉ W) :
    W ⊔ _root_.Submodule.span K {y} = ⊤ ↔ Module.finrank K (N ⧸ W) = 1 := by
  have hne : W.mkQ y ≠ 0 := by
    rwa [W.mkQ_apply, ne_eq, _root_.Submodule.Quotient.mk_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply (finrank_eq_one_iff_of_ne_zero (W.mkQ y) hne).mpr
    rwa [← Set.image_singleton (f := W.mkQ), ← _root_.Submodule.map_span, W.map_mkQ_eq_top]
  · have hspan : _root_.Submodule.span K {W.mkQ y} = ⊤ :=
      (TauCeti.span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one h (W.mkQ y)).mpr hne
    rw [← Set.image_singleton (f := W.mkQ), ← _root_.Submodule.map_span] at hspan
    have hcomap := congrArg (_root_.Submodule.comap W.mkQ) hspan
    rwa [_root_.Submodule.comap_map_eq, W.ker_mkQ, sup_comm, _root_.Submodule.comap_top] at hcomap

end PaperLib.Submodule

namespace PaperLib.LinearMap

section DivisionRingBasic

universe w u v

variable {K : Type w} {M : Type u} {N : Type v} [DivisionRing K] [AddCommMonoid M]
  [AddCommGroup N] [Module K M] [Module K N]

/-- Over a division ring $K$, if $f : M \to N$ has corank one, then $\mathrm{im}\,f \neq \top$. -/
theorem IsCorankOne.range_ne_top {f : M →ₗ[K] N} (hf : IsCorankOne f) :
    _root_.LinearMap.range f ≠ ⊤ := by
  intro htop
  have hsub : Subsingleton (N ⧸ _root_.LinearMap.range f) :=
    _root_.Submodule.Quotient.subsingleton_iff.mpr htop
  have hzero : Module.finrank K (N ⧸ _root_.LinearMap.range f) = 0 :=
    Module.finrank_zero_of_subsingleton
  exact one_ne_zero (hf.finrank_quotient_range.symm.trans hzero)

/-- Over a division ring $K$, no corank-one linear map $f : M \to N$ is surjective. -/
theorem IsCorankOne.not_surjective {f : M →ₗ[K] N} (hf : IsCorankOne f) :
    ¬ Function.Surjective f :=
  fun hsurj ↦ hf.range_ne_top (_root_.LinearMap.range_eq_top.mpr hsurj)

/-- Over a division ring $K$, if $f : M \to N$ has corank one, then its codomain $N$ is
nontrivial. -/
theorem IsCorankOne.nontrivial_codomain {f : M →ₗ[K] N} (hf : IsCorankOne f) :
    Nontrivial N := by
  have : Nontrivial (N ⧸ _root_.LinearMap.range f) :=
    Module.nontrivial_of_finrank_eq_succ hf.finrank_quotient_range
  exact (_root_.Submodule.Quotient.mk_surjective (_root_.LinearMap.range f)).nontrivial

/-- Over a division ring $K$, for any $K$-linear map $f : M \to N$ and any vector
$y \notin \mathrm{im}\,f$, $f$ has corank one if and only if $\mathrm{im}\,f + K \cdot y = \top$. -/
theorem isCorankOne_iff_range_sup_span_singleton_eq_top {f : M →ₗ[K] N} {y : N}
    (hy : y ∉ _root_.LinearMap.range f) :
    IsCorankOne f ↔ _root_.LinearMap.range f ⊔ _root_.Submodule.span K {y} = ⊤ := by
  rw [isCorankOne_iff,
    (PaperLib.Submodule.sup_span_singleton_eq_top_iff_finrank_quotient_eq_one hy).symm]

end DivisionRingBasic

section Functorial

universe w u' u v v'

variable {K : Type w} [DivisionRing K]

/-- Precomposing a $K$-linear map $f : M \to N$ with a surjective $K$-linear map
$g : L \twoheadrightarrow M$ preserves the corank-one property. -/
theorem isCorankOne_comp_iff_of_surjective {L : Type u'} {M : Type u} {N : Type v}
    [AddCommMonoid L] [AddCommMonoid M] [AddCommGroup N] [Module K L] [Module K M] [Module K N]
    (f : M →ₗ[K] N) {g : L →ₗ[K] M} (hg : Function.Surjective g) :
    IsCorankOne (f.comp g) ↔ IsCorankOne f := by
  rw [isCorankOne_iff, isCorankOne_iff,
    _root_.LinearMap.range_comp_of_range_eq_top f (_root_.LinearMap.range_eq_top.mpr hg)]

/-- Precomposing a $K$-linear map $f : M \to N$ with a $K$-linear equivalence $e : L \simeq_K M$
preserves `PaperLib.LinearMap.IsCorankOne`. -/
@[simp, grind =]
theorem isCorankOne_comp_equiv_iff {L : Type u'} {M : Type u} {N : Type v}
    [AddCommMonoid L] [AddCommMonoid M] [AddCommGroup N] [Module K L] [Module K M] [Module K N]
    (f : M →ₗ[K] N) (e : L ≃ₗ[K] M) :
    IsCorankOne (f.comp (e : L →ₗ[K] M)) ↔ IsCorankOne f :=
  isCorankOne_comp_iff_of_surjective f e.surjective

/-- Postcomposing a $K$-linear map $f : M \to N$ with a $K$-linear equivalence $e : N \simeq_K N'$
preserves `PaperLib.LinearMap.IsCorankOne`. -/
@[simp, grind =]
theorem isCorankOne_equiv_comp_iff {M : Type u} {N : Type v} {N' : Type v'}
    [AddCommMonoid M] [AddCommGroup N] [AddCommGroup N'] [Module K M] [Module K N] [Module K N']
    (e : N ≃ₗ[K] N') (f : M →ₗ[K] N) :
    IsCorankOne ((e : N →ₗ[K] N').comp f) ↔ IsCorankOne f := by
  rw [isCorankOne_iff, isCorankOne_iff,
    ← (_root_.Submodule.Quotient.equiv (_root_.LinearMap.range f)
      (_root_.LinearMap.range ((e : N →ₗ[K] N').comp f)) e
      (_root_.LinearMap.range_comp f (e : N →ₗ[K] N')).symm).finrank_eq]

end Functorial

end PaperLib.LinearMap

namespace PaperLib.LinearEquiv

universe w u v

variable {K : Type w} {V : Type u} {W : Type v} [Field K] [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W]

/-- Over a commutative field $K$, conjugating an endomorphism $A \in \mathrm{End}_K(V)$ by a
$K$-linear equivalence $e : V \simeq_K W$ via `LinearEquiv.conj` preserves
`PaperLib.LinearMap.IsCorankOne`. -/
@[simp, grind =]
theorem isCorankOne_conj_iff (e : V ≃ₗ[K] W) (A : Module.End K V) :
    PaperLib.LinearMap.IsCorankOne (e.conj A) ↔ PaperLib.LinearMap.IsCorankOne A := by
  rw [e.conj_apply, PaperLib.LinearMap.isCorankOne_comp_equiv_iff,
    PaperLib.LinearMap.isCorankOne_equiv_comp_iff]

end PaperLib.LinearEquiv

namespace PaperLib.LinearMap

section DualTranspose

universe w u v

variable {K : Type w} {M : Type u} {N : Type v} [Field K] [AddCommGroup M] [AddCommGroup N]
  [Module K M] [Module K N]

/-- Over a field $K$ (with no finite-dimensionality assumption on $M$ or $N$), a $K$-linear map
$f : M \to N$ has corank one if and only if the kernel of its algebraic transpose
$f^* : N^* \to M^*$ has dimension $1$. -/
theorem isCorankOne_iff_finrank_ker_dualMap_eq_one (f : M →ₗ[K] N) :
    IsCorankOne f ↔ Module.finrank K (_root_.LinearMap.ker f.dualMap) = 1 := by
  rw [isCorankOne_iff, f.finrank_ker_dualMap_eq_finrank_quotient_range]

/-- Over a field $K$ (with no finite-dimensionality assumption on $M$ or $N$), the algebraic
transpose $f^* : N^* \to M^*$ of a $K$-linear map $f : M \to N$ has corank one if and only if
$\dim_K(\ker f) = 1$. -/
theorem isCorankOne_dualMap_iff_finrank_ker_eq_one (f : M →ₗ[K] N) :
    IsCorankOne f.dualMap ↔ Module.finrank K (_root_.LinearMap.ker f) = 1 := by
  rw [isCorankOne_iff, f.finrank_quotient_range_dualMap]

end DualTranspose

end PaperLib.LinearMap

end CorankOneProperties

section CorankOneFiniteDimensional

namespace PaperLib.LinearMap

section EqualFinrank

universe w u v

variable {K : Type w} {M : Type u} {N : Type v} [DivisionRing K] [AddCommGroup M] [Module K M]
  [Module.Finite K M] [AddCommGroup N] [Module K N] [Module.Finite K N]

/-- Over a division ring $K$, if $M$ and $N$ are finite-dimensional left $K$-vector spaces with
$\dim_K M = \dim_K N$, then a $K$-linear map $f : M \to N$ has corank one if and only if
$\dim_K(\ker f) = 1$. -/
theorem isCorankOne_iff_finrank_ker_eq_one_of_finrank_eq (f : M →ₗ[K] N)
    (hMN : Module.finrank K M = Module.finrank K N) :
    IsCorankOne f ↔ Module.finrank K (_root_.LinearMap.ker f) = 1 := by
  rw [isCorankOne_iff, finrank_quotient_range_eq_finrank_ker_of_finrank_eq f hMN]

end EqualFinrank

section FiniteCodomain

universe w u v

variable {K : Type w} {M : Type u} {N : Type v} [DivisionRing K] [AddCommMonoid M]
  [AddCommGroup N] [Module K M] [Module K N] [Module.Finite K N]

/-- If a $K$-linear map $f : M \to N$ into a finite-dimensional left $K$-vector space $N$ over a
division ring $K$ has corank one, then $\dim_K(\mathrm{im}\,f) + 1 = \dim_K N$. -/
theorem IsCorankOne.finrank_range_add_one {f : M →ₗ[K] N} (hf : IsCorankOne f) :
    Module.finrank K (_root_.LinearMap.range f) + 1 = Module.finrank K N := by
  have hq := _root_.Submodule.finrank_quotient_add_finrank (_root_.LinearMap.range f)
  rw [hf.finrank_quotient_range] at hq
  omega

/-- If a $K$-linear map $f : M \to N$ into a finite-dimensional left $K$-vector space $N$ over a
division ring $K$ has corank one, then $1 \le \dim_K N$. -/
theorem IsCorankOne.one_le_finrank {f : M →ₗ[K] N} (hf : IsCorankOne f) :
    1 ≤ Module.finrank K N := by
  have hr := hf.finrank_range_add_one
  omega

/-- If a $K$-linear map $f : M \to N$ into a finite-dimensional left $K$-vector space $N$ over a
division ring $K$ has corank one, then $\dim_K(\mathrm{im}\,f) = \dim_K N - 1$. -/
theorem IsCorankOne.finrank_range_eq_sub_one {f : M →ₗ[K] N} (hf : IsCorankOne f) :
    Module.finrank K (_root_.LinearMap.range f) = Module.finrank K N - 1 := by
  have hr := hf.finrank_range_add_one
  omega

end FiniteCodomain

section FiniteEndomorphism

universe w u

variable {K : Type w} {V : Type u} [DivisionRing K] [AddCommGroup V] [Module K V]
  [Module.Finite K V]

/-- On a finite-dimensional left $K$-vector space $V$ over a division ring $K$, a $K$-linear
endomorphism $A : V \to V$ has corank one if and only if $\dim_K(\ker A) = 1$. -/
theorem isCorankOne_iff_finrank_ker_eq_one (A : V →ₗ[K] V) :
    IsCorankOne A ↔ Module.finrank K (_root_.LinearMap.ker A) = 1 :=
  isCorankOne_iff_finrank_ker_eq_one_of_finrank_eq A rfl

/-- If $A : V \to V$ is a corank-one endomorphism of a finite-dimensional left $K$-vector space $V$
over a division ring $K$, then $\dim_K(\ker A) = 1$. -/
theorem IsCorankOne.finrank_ker {A : V →ₗ[K] V} (hA : IsCorankOne A) :
    Module.finrank K (_root_.LinearMap.ker A) = 1 :=
  (isCorankOne_iff_finrank_ker_eq_one A).mp hA

/-- If $A : V \to V$ is a corank-one endomorphism of a finite-dimensional left $K$-vector space $V$
over a division ring $K$, then $\ker A \neq \bot$. -/
theorem IsCorankOne.ker_ne_bot {A : V →ₗ[K] V} (hA : IsCorankOne A) :
    _root_.LinearMap.ker A ≠ ⊥ := by
  intro hbot
  have hk := hA.finrank_ker
  rw [hbot, finrank_bot] at hk
  exact one_ne_zero hk.symm

/-- If $A : V \to V$ is a corank-one endomorphism of a finite-dimensional left $K$-vector space $V$
over a division ring $K$, then $A$ is not injective. -/
theorem IsCorankOne.not_injective {A : V →ₗ[K] V} (hA : IsCorankOne A) :
    ¬ Function.Injective A :=
  fun hinj ↦ hA.ker_ne_bot (_root_.LinearMap.ker_eq_bot.mpr hinj)

end FiniteEndomorphism

section FiniteFieldDual

universe w u

variable {K : Type w} {V : Type u} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- On a finite-dimensional vector space $V$ over a commutative field $K$, the algebraic transpose
$A^* : V^* \to V^*$ of an endomorphism $A : V \to V$ has corank one if and only if $A$ has corank
one. -/
@[simp, grind =]
theorem isCorankOne_dualMap_iff (A : V →ₗ[K] V) :
    IsCorankOne A.dualMap ↔ IsCorankOne A := by
  rw [isCorankOne_dualMap_iff_finrank_ker_eq_one A, isCorankOne_iff_finrank_ker_eq_one A]

end FiniteFieldDual

section Witnesses

/-- Over any division ring $K$, the second-coordinate projection endomorphism
$(x, y) \mapsto (0, y)$ on $K \times K$ has corank one. -/
theorem isCorankOne_inr_comp_snd {K : Type*} [DivisionRing K] :
    IsCorankOne ((_root_.LinearMap.inr K K K).comp (_root_.LinearMap.snd K K K)) := by
  rw [isCorankOne_iff_finrank_ker_eq_one]
  have hker :
      _root_.LinearMap.ker ((_root_.LinearMap.inr K K K).comp (_root_.LinearMap.snd K K K)) =
        _root_.LinearMap.range (_root_.LinearMap.inl K K K) := by
    ext ⟨x, y⟩
    simp [Prod.ext_iff, eq_comm]
  rw [hker,
    ← (_root_.LinearEquiv.ofInjective (_root_.LinearMap.inl K K K)
      _root_.LinearMap.inl_injective).finrank_eq,
    Module.finrank_self]

/-- Non-vacuity witness for `PaperLib.LinearMap.IsCorankOne` on $\mathbb{R} \times \mathbb{R}$: the
second-coordinate projection $(x, y) \mapsto (0, y)$ is a nonzero, non-identity $\mathbb{R}$-linear
endomorphism of corank one. -/
theorem exists_isCorankOne :
    ∃ A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), A ≠ 0 ∧ A ≠ _root_.LinearMap.id ∧ IsCorankOne A := by
  refine ⟨(_root_.LinearMap.inr ℝ ℝ ℝ).comp (_root_.LinearMap.snd ℝ ℝ ℝ), ?_, ?_,
    isCorankOne_inr_comp_snd⟩
  · intro h
    have h01 := DFunLike.congr_fun h (0, 1)
    simp at h01
  · intro h
    have h10 := DFunLike.congr_fun h (1, 0)
    simp at h10

/-- Non-tautology witness for `PaperLib.LinearMap.IsCorankOne` on $\mathbb{R} \times \mathbb{R}$:
scaling by $2$ is a nonzero, non-identity $\mathbb{R}$-linear endomorphism that does not have corank
one. -/
theorem exists_not_isCorankOne :
    ∃ A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), A ≠ 0 ∧ A ≠ _root_.LinearMap.id ∧ ¬ IsCorankOne A := by
  refine ⟨(2 : ℝ) • _root_.LinearMap.id, ?_, ?_, ?_⟩
  · intro h
    have h10 := congrArg Prod.fst (DFunLike.congr_fun h (1, 0))
    norm_num at h10
  · intro h
    have h10 := congrArg Prod.fst (DFunLike.congr_fun h (1, 0))
    norm_num at h10
  · rw [isCorankOne_iff_finrank_ker_eq_one]
    have hker :
        _root_.LinearMap.ker ((2 : ℝ) • (_root_.LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = ⊥ := by
      ext ⟨x, y⟩
      simp [Prod.ext_iff]
    rw [hker, finrank_bot]
    exact zero_ne_one

/-- Infinite-dimensional sharpness witness over any division ring $K$: the unilateral right shift
on finitely supported sequences $\mathbb{N} \to_0 K$ is an injective $K$-linear endomorphism
($\ker S = \bot$) that nevertheless has corank one, showing that the finite-generation hypothesis
cannot be dropped from cokernel-nullity equality. -/
theorem exists_injective_isCorankOne_finsupp_nat {K : Type*} [DivisionRing K] :
    ∃ S : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K), Function.Injective S ∧ IsCorankOne S := by
  let S : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K) :=
    { toFun := Finsupp.mapDomain Nat.succ
      map_add' := fun _ _ ↦ Finsupp.mapDomain_add
      map_smul' := fun _ _ ↦ Finsupp.mapDomain_smul _ _ }
  have hS_inj : Function.Injective S := Finsupp.mapDomain_injective Nat.succ_injective
  have he0_notMem : Finsupp.single (0 : ℕ) (1 : K) ∉ _root_.LinearMap.range S := by
    rintro ⟨f, hf⟩
    have h0 := DFunLike.congr_fun hf 0
    change (Finsupp.mapDomain Nat.succ f) 0 = (Finsupp.single (0 : ℕ) (1 : K)) 0 at h0
    have hmap0 : (Finsupp.mapDomain Nat.succ f) 0 = 0 :=
      Finsupp.mapDomain_of_notMem_range f 0 (by rintro ⟨n, hn⟩; exact Nat.succ_ne_zero n hn)
    rw [hmap0, Finsupp.single_eq_same] at h0
    exact zero_ne_one h0
  refine ⟨S, hS_inj, (isCorankOne_iff_range_sup_span_singleton_eq_top he0_notMem).mpr ?_⟩
  rw [eq_top_iff]
  intro x _
  have hdecomp :
      x = S (x.comapDomain Nat.succ Nat.succ_injective.injOn) +
        x 0 • Finsupp.single (0 : ℕ) (1 : K) := by
    ext n
    cases n with
    | zero =>
      have hmap0 : (S (x.comapDomain Nat.succ Nat.succ_injective.injOn)) 0 = 0 :=
        Finsupp.mapDomain_of_notMem_range _ 0 (by rintro ⟨k, hk⟩; exact Nat.succ_ne_zero k hk)
      simp [hmap0]
    | succ k =>
      have hmapk :
          (S (x.comapDomain Nat.succ Nat.succ_injective.injOn)) (k + 1) = x (k + 1) := by
        change (Finsupp.mapDomain Nat.succ (x.comapDomain Nat.succ Nat.succ_injective.injOn))
          (Nat.succ k) = x (k + 1)
        rw [Finsupp.mapDomain_apply_of_injective Nat.succ_injective, Finsupp.comapDomain_apply]
      simp [hmapk]
  rw [hdecomp]
  exact _root_.Submodule.add_mem_sup ⟨_, rfl⟩
    (_root_.Submodule.smul_mem _ _ (_root_.Submodule.subset_span (Set.mem_singleton _)))

end Witnesses

end PaperLib.LinearMap

end CorankOneFiniteDimensional
