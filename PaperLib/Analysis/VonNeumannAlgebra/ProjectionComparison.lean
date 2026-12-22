module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Algebra.Star.PartialIsometry

/-!
# Projection Range Order and Murray–von Neumann Comparison

This module develops the algebraic and spatial comparison theory of self-adjoint projections
(`IsStarProjection`) via partial isometries (`IsStarPartialIsometry`), together with finite,
infinite, minimal, and abelian projections, diffuseness, and projection-finiteness at their
natural $*$-algebraic and $C^*$-algebraic generality.

## Main declarations

- `StarProjection.starProjectionSet`, `StarProjection.IsCentralStarProjection`,
  `StarProjection.ProjLe`, `StarProjection.MurrayVonNeumannEquiv`,
  `StarProjection.MurrayVonNeumannSubequiv`, `StarProjection.ProjLt`: $*$-projection subsets,
  central $*$-projections, range order $p \le_{\mathrm{proj}} q$, and Murray–von Neumann
  equivalence, subequivalence, and strict subequivalence.
- `StarProjection.projLe_iff_mul_eq_right`, `StarProjection.starProjectionPartialOrder`,
  `Submodule.projLe_starProjection_iff`, `Submodule.starProjection_mul_starProjection_eq_zero_iff`,
  `StarProjection.normalized_partialIsometry_of_star_mul`,
  `StarProjection.MurrayVonNeumannEquiv.normalizedWitness`, `StarProjection.starProjectionSetoid`,
  `StarProjection.MurrayVonNeumannEquiv.add`, `StarProjection.MurrayVonNeumannSubequiv.add`,
  `StarProjection.IsCentralStarProjection.cstar_mul_eq_zero_of_murrayVonNeumannEquiv`: algebraic
  and Hilbert-space range-order calculus, partial-isometry normalization, orthogonal additivity,
  and central-projection invariance and $C^*$-annihilation.
- `StarProjection.IsFiniteProjection`, `StarProjection.IsInfiniteProjection`,
  `StarProjection.IsProjectionFinite`, `StarProjection.IsMinimalProjection`,
  `StarProjection.IsDiffuse`, `StarProjection.IsAbelianProjection`, `Int.evenStarSubalgebra`,
  `Int.isDiffuse_evenStarSubalgebra`: finiteness, minimality, diffuseness, abelian corners, and
  `[Nontrivial]` diffuse witness $2\mathbb{Z}$.
-/

@[expose] public section

open scoped InnerProductSpace

namespace StarProjection

/-! ### Projection Range Order and Murray–von Neumann Comparison -/

section Definitions

variable {M N : Type*}

/-- The set $\mathcal{P}(M) = \{p \in M : p^2 = p \text{ and } p^* = p\}$ of $*$-projections in a
type $M$ equipped with multiplication and star. -/
def starProjectionSet (M : Type*) [Mul M] [Star M] : Set M :=
  {p : M | IsStarProjection p}

/-- Definitional unfolding of `StarProjection.starProjectionSet`. -/
lemma starProjectionSet_def (M : Type*) [Mul M] [Star M] :
    starProjectionSet M = {p : M | IsStarProjection p} := rfl

/-- Membership in `starProjectionSet M` is equivalent to `IsStarProjection`. -/
@[simp, grind =]
lemma mem_starProjectionSet_iff [Mul M] [Star M] {p : M} :
    p ∈ starProjectionSet M ↔ IsStarProjection p := Iff.rfl

/-- An element $z \in M$ is a central $*$-projection if $z$ is a $*$-projection and $x z = z x$ for
every $x \in M$. -/
def IsCentralStarProjection [Mul M] [Star M] (z : M) : Prop :=
  IsStarProjection z ∧ ∀ x : M, x * z = z * x

/-- Definitional unfolding of `StarProjection.IsCentralStarProjection`. -/
lemma isCentralStarProjection_def [Mul M] [Star M] (z : M) :
    IsCentralStarProjection z = (IsStarProjection z ∧ ∀ x : M, x * z = z * x) := rfl

/-- Defining equivalence for `StarProjection.IsCentralStarProjection`. -/
@[grind =]
lemma isCentralStarProjection_iff [Mul M] [Star M] {z : M} :
    IsCentralStarProjection z ↔ IsStarProjection z ∧ ∀ x : M, x * z = z * x := Iff.rfl

/-- Every central $*$-projection is a $*$-projection. -/
lemma IsCentralStarProjection.isStarProjection [Mul M] [Star M] {z : M}
    (hz : IsCentralStarProjection z) : IsStarProjection z := hz.1

/-- A central $*$-projection commutes with every element: $x z = z x$. -/
lemma IsCentralStarProjection.mul_comm [Mul M] [Star M] {z : M}
    (hz : IsCentralStarProjection z) (x : M) : x * z = z * x := hz.2 x

/-- A central $*$-projection satisfies `Commute z x` for every $x$. -/
lemma IsCentralStarProjection.commute [Mul M] [Star M] {z : M}
    (hz : IsCentralStarProjection z) (x : M) : Commute z x := (hz.mul_comm x).symm

/-- Zero is a central $*$-projection. -/
@[simp]
lemma isCentralStarProjection_zero [NonUnitalNonAssocSemiring M] [StarAddMonoid M] :
    IsCentralStarProjection (0 : M) :=
  ⟨.zero M, fun _ ↦ by rw [mul_zero, zero_mul]⟩

/-- One is a central $*$-projection. -/
@[simp]
lemma isCentralStarProjection_one [MulOneClass M] [StarMul M] :
    IsCentralStarProjection (1 : M) :=
  ⟨.one M, fun _ ↦ by rw [mul_one, one_mul]⟩

/-- The projection range relation $p \le_{\mathrm{proj}} q$ on a multiplicative type $M$, defined
by $p q = p$. -/
def ProjLe [Mul M] (p q : M) : Prop :=
  p * q = p

/-- Definitional unfolding of `StarProjection.ProjLe`. -/
lemma projLe_def [Mul M] (p q : M) : ProjLe p q = (p * q = p) := rfl

/-- Defining equivalence for `StarProjection.ProjLe` ($p \le_{\mathrm{proj}} q \iff p q = p$). -/
@[grind =]
lemma projLe_iff [Mul M] {p q : M} : ProjLe p q ↔ p * q = p := Iff.rfl

/-- Extract the multiplicative identity $p q = p$ from `ProjLe p q`. -/
lemma ProjLe.mul_eq [Mul M] {p q : M} (h : ProjLe p q) : p * q = p := h

/-- Multiplicative homomorphisms preserve `ProjLe`. -/
lemma ProjLe.map [Mul M] [Mul N] {F : Type*} [FunLike F M N] [MulHomClass F M N]
    {p q : M} (h : ProjLe p q) (f : F) : ProjLe (f p) (f q) := by
  rw [projLe_iff, ← map_mul, h.mul_eq]

/-- Multiplicative isomorphisms preserve and reflect `ProjLe`. -/
lemma projLe_map_mulEquiv_iff [Mul M] [Mul N] (e : M ≃* N) {p q : M} :
    ProjLe (e p) (e q) ↔ ProjLe p q := by
  rw [projLe_iff, projLe_iff, ← map_mul, e.injective.eq_iff]

/-- Zero lies below every element in the projection range relation. -/
@[simp]
lemma projLe_zero_left [MulZeroClass M] (q : M) : ProjLe (0 : M) q := zero_mul q

/-- Every element lies below `1` in the projection range relation. -/
@[simp]
lemma projLe_one_right [MulOneClass M] (p : M) : ProjLe p (1 : M) := mul_one p

/-- Two elements $p, q \in M$ are Murray–von Neumann equivalent ($p \sim_M q$) if there exists
$v \in M$ satisfying $v^* v = p$ and $v v^* = q$. -/
def MurrayVonNeumannEquiv [Mul M] [Star M] (p q : M) : Prop :=
  ∃ v : M, star v * v = p ∧ v * star v = q

/-- Definitional unfolding of `StarProjection.MurrayVonNeumannEquiv`. -/
lemma murrayVonNeumannEquiv_def [Mul M] [Star M] (p q : M) :
    MurrayVonNeumannEquiv p q = (∃ v : M, star v * v = p ∧ v * star v = q) := rfl

/-- Defining equivalence for `StarProjection.MurrayVonNeumannEquiv` ($p \sim_M q$). -/
@[grind =]
lemma murrayVonNeumannEquiv_iff [Mul M] [Star M] {p q : M} :
    MurrayVonNeumannEquiv p q ↔ ∃ v : M, star v * v = p ∧ v * star v = q := Iff.rfl

/-- Chosen algebraic witness $v \in M$ for a Murray–von Neumann equivalence $p \sim_M q$. -/
noncomputable def MurrayVonNeumannEquiv.witness [Mul M] [Star M] {p q : M}
    (h : MurrayVonNeumannEquiv p q) : M := h.choose

/-- Defining equations satisfied by `MurrayVonNeumannEquiv.witness`. -/
lemma MurrayVonNeumannEquiv.witness_spec [Mul M] [Star M] {p q : M}
    (h : MurrayVonNeumannEquiv p q) :
    star h.witness * h.witness = p ∧ h.witness * star h.witness = q := h.choose_spec

/-- Source projection equation $v^* v = p$ for `MurrayVonNeumannEquiv.witness`. -/
@[simp, grind =]
lemma MurrayVonNeumannEquiv.star_witness_mul_witness [Mul M] [Star M] {p q : M}
    (h : MurrayVonNeumannEquiv p q) : star h.witness * h.witness = p := h.witness_spec.1

/-- Range projection equation $v v^* = q$ for `MurrayVonNeumannEquiv.witness`. -/
@[simp, grind =]
lemma MurrayVonNeumannEquiv.witness_mul_star_witness [Mul M] [Star M] {p q : M}
    (h : MurrayVonNeumannEquiv p q) : h.witness * star h.witness = q := h.witness_spec.2

/-- Multiplicative $*$-homomorphisms preserve Murray–von Neumann equivalence. -/
lemma MurrayVonNeumannEquiv.map [Mul M] [Star M] [Mul N] [Star N]
    {F : Type*} [FunLike F M N] [MulHomClass F M N] [StarHomClass F M N]
    {p q : M} (h : MurrayVonNeumannEquiv p q) (f : F) :
    MurrayVonNeumannEquiv (f p) (f q) := by
  rcases h with ⟨v, hvp, hvq⟩
  exact ⟨f v, by rw [← map_star, ← map_mul, hvp], by rw [← map_star, ← map_mul, hvq]⟩

/-- Multiplicative $*$-isomorphisms preserve and reflect Murray–von Neumann equivalence. -/
lemma murrayVonNeumannEquiv_map_mulEquiv_iff [Mul M] [Star M] [Mul N] [Star N]
    (e : M ≃* N) [StarHomClass (M ≃* N) M N] {p q : M} :
    MurrayVonNeumannEquiv (e p) (e q) ↔ MurrayVonNeumannEquiv p q := by
  refine ⟨fun ⟨w, hwp, hwq⟩ ↦ ⟨e.symm w, ?_, ?_⟩, fun h ↦ h.map e⟩
  · exact e.injective (by rw [map_mul, map_star, e.apply_symm_apply, hwp])
  · exact e.injective (by rw [map_mul, map_star, e.apply_symm_apply, hwq])

/-- An element $p \in M$ is Murray–von Neumann subequivalent to $q \in M$ ($p \precsim_M q$) if
there exists a $*$-projection $r \in \mathcal{P}(M)$ satisfying $r \le_{\mathrm{proj}} q$ and
$p \sim_M r$. -/
def MurrayVonNeumannSubequiv [Mul M] [Star M] (p q : M) : Prop :=
  ∃ r : M, IsStarProjection r ∧ ProjLe r q ∧ MurrayVonNeumannEquiv p r

/-- Definitional unfolding of `StarProjection.MurrayVonNeumannSubequiv`. -/
lemma murrayVonNeumannSubequiv_def [Mul M] [Star M] (p q : M) :
    MurrayVonNeumannSubequiv p q =
      (∃ r : M, IsStarProjection r ∧ ProjLe r q ∧ MurrayVonNeumannEquiv p r) := rfl

/-- Defining equivalence for `StarProjection.MurrayVonNeumannSubequiv` ($p \precsim_M q$). -/
@[grind =]
lemma murrayVonNeumannSubequiv_iff [Mul M] [Star M] {p q : M} :
    MurrayVonNeumannSubequiv p q ↔
      ∃ r : M, IsStarProjection r ∧ ProjLe r q ∧ MurrayVonNeumannEquiv p r := Iff.rfl

/-- Chosen intermediate $*$-projection $r \in \mathcal{P}(M)$ witnessing $p \precsim_M q$. -/
noncomputable def MurrayVonNeumannSubequiv.subproj [Mul M] [Star M] {p q : M}
    (h : MurrayVonNeumannSubequiv p q) : M := h.choose

/-- Defining properties satisfied by `MurrayVonNeumannSubequiv.subproj`. -/
lemma MurrayVonNeumannSubequiv.subproj_spec [Mul M] [Star M] {p q : M}
    (h : MurrayVonNeumannSubequiv p q) :
    IsStarProjection h.subproj ∧ ProjLe h.subproj q ∧ MurrayVonNeumannEquiv p h.subproj :=
  h.choose_spec

/-- The chosen subprojection `h.subproj` is a $*$-projection. -/
lemma MurrayVonNeumannSubequiv.isStarProjection_subproj [Mul M] [Star M] {p q : M}
    (h : MurrayVonNeumannSubequiv p q) : IsStarProjection h.subproj := h.subproj_spec.1

/-- The chosen subprojection satisfies `ProjLe h.subproj q`. -/
lemma MurrayVonNeumannSubequiv.projLe_subproj [Mul M] [Star M] {p q : M}
    (h : MurrayVonNeumannSubequiv p q) : ProjLe h.subproj q := h.subproj_spec.2.1

/-- The chosen subprojection satisfies `MurrayVonNeumannEquiv p h.subproj`. -/
lemma MurrayVonNeumannSubequiv.murrayVonNeumannEquiv_subproj [Mul M] [Star M] {p q : M}
    (h : MurrayVonNeumannSubequiv p q) : MurrayVonNeumannEquiv p h.subproj := h.subproj_spec.2.2

/-- Multiplicative $*$-homomorphisms preserve Murray–von Neumann subequivalence. -/
lemma MurrayVonNeumannSubequiv.map [Mul M] [Star M] [Mul N] [Star N]
    {F : Type*} [FunLike F M N] [MulHomClass F M N] [StarHomClass F M N]
    {p q : M} (h : MurrayVonNeumannSubequiv p q) (f : F) :
    MurrayVonNeumannSubequiv (f p) (f q) := by
  rcases h with ⟨r, hr, hrq, hpr⟩
  exact ⟨f r, hr.map f, hrq.map f, hpr.map f⟩

/-- Multiplicative $*$-isomorphisms preserve and reflect Murray–von Neumann subequivalence. -/
lemma murrayVonNeumannSubequiv_map_mulEquiv_iff [Mul M] [Star M] [Mul N] [Star N]
    (e : M ≃* N) [StarHomClass (M ≃* N) M N] {p q : M} :
    MurrayVonNeumannSubequiv (e p) (e q) ↔ MurrayVonNeumannSubequiv p q := by
  refine ⟨fun ⟨f, hf, hfq, hpf⟩ ↦ ⟨e.symm f, ⟨?_, ?_⟩, ?_, ?_⟩, fun h ↦ h.map e⟩
  · exact e.injective (by rw [map_mul, e.apply_symm_apply]; exact hf.isIdempotentElem.eq)
  · exact e.injective (by rw [map_star, e.apply_symm_apply]; exact hf.isSelfAdjoint.star_eq)
  · rwa [← projLe_map_mulEquiv_iff e, e.apply_symm_apply]
  · rwa [← murrayVonNeumannEquiv_map_mulEquiv_iff e, e.apply_symm_apply]

/-- Strict Murray–von Neumann subequivalence $p \prec_M q$, meaning $p \precsim_M q$ and
$p \nsim_M q$. -/
def ProjLt [Mul M] [Star M] (p q : M) : Prop :=
  MurrayVonNeumannSubequiv p q ∧ ¬ MurrayVonNeumannEquiv p q

/-- Definitional unfolding of `StarProjection.ProjLt`. -/
lemma projLt_def [Mul M] [Star M] (p q : M) :
    ProjLt p q = (MurrayVonNeumannSubequiv p q ∧ ¬ MurrayVonNeumannEquiv p q) := rfl

/-- Defining equivalence for strict subequivalence `StarProjection.ProjLt` ($p \prec_M q$). -/
@[grind =]
lemma projLt_iff [Mul M] [Star M] {p q : M} :
    ProjLt p q ↔ MurrayVonNeumannSubequiv p q ∧ ¬ MurrayVonNeumannEquiv p q := Iff.rfl

/-- Extract weak subequivalence $p \precsim_M q$ from strict subequivalence $p \prec_M q$. -/
lemma ProjLt.murrayVonNeumannSubequiv [Mul M] [Star M] {p q : M} (h : ProjLt p q) :
    MurrayVonNeumannSubequiv p q := h.1

/-- Extract non-equivalence $p \nsim_M q$ from strict subequivalence $p \prec_M q$. -/
lemma ProjLt.not_murrayVonNeumannEquiv [Mul M] [Star M] {p q : M} (h : ProjLt p q) :
    ¬ MurrayVonNeumannEquiv p q := h.2

end Definitions

/-! ### Algebraic Calculus of Projection Comparison -/

section AlgebraicCalculus

variable {M : Type*}

/-- Orthogonality of $*$-projections in a $*$-multiplicative additive monoid is symmetric:
$p q = 0$ implies $q p = 0$. -/
lemma mul_eq_zero_symm_of_isStarProjection [NonUnitalNonAssocSemiring M] [StarRing M] {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p * q = 0) : q * p = 0 := by
  simpa only [star_mul, star_zero, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using
    congrArg star h

/-- Two $*$-projections satisfy $p q = 0$ if and only if $q p = 0$. -/
lemma mul_eq_zero_iff_of_isStarProjection [NonUnitalNonAssocSemiring M] [StarRing M] {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) : p * q = 0 ↔ q * p = 0 :=
  ⟨mul_eq_zero_symm_of_isStarProjection hp hq, mul_eq_zero_symm_of_isStarProjection hq hp⟩

/-- For $*$-projections $p, q \in \mathcal{P}(M)$, $p \le_{\mathrm{proj}} q$ holds if and only if
$q p = p$. -/
theorem projLe_iff_mul_eq_right [Mul M] [StarMul M] {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    ProjLe p q ↔ q * p = p := by
  rw [projLe_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star h
  · simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star h

/-- Right multiplication identity $q p = p$ for $*$-projections with $p \le_{\mathrm{proj}} q$. -/
lemma ProjLe.mul_eq_right [Mul M] [StarMul M] {p q : M}
    (h : ProjLe p q) (hp : IsStarProjection p) (hq : IsStarProjection q) : q * p = p :=
  (projLe_iff_mul_eq_right hp hq).mp h

/-- If $p, q \in \mathcal{P}(M)$ satisfy $p \le_{\mathrm{proj}} q$, then $p$ and $q$ commute
($p q = q p = p$). -/
theorem ProjLe.commute [Mul M] [StarMul M] {p q : M}
    (h : ProjLe p q) (hp : IsStarProjection p) (hq : IsStarProjection q) : Commute p q :=
  h.mul_eq.trans (h.mul_eq_right hp hq).symm

/-- Reflexivity of $\le_{\mathrm{proj}}$ on $\mathcal{P}(M)$. -/
theorem projLe_refl [Mul M] [Star M] {p : M} (hp : IsStarProjection p) :
    ProjLe p p :=
  hp.isIdempotentElem.eq

/-- Antisymmetry of $\le_{\mathrm{proj}}$ on $\mathcal{P}(M)$. -/
theorem ProjLe.antisymm [Mul M] [StarMul M] {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : ProjLe p q) (hqp : ProjLe q p) : p = q :=
  hpq.mul_eq.symm.trans (hqp.mul_eq_right hq hp)

/-- Transitivity of $\le_{\mathrm{proj}}$ in any semigroup. -/
theorem ProjLe.trans [Semigroup M] {p q r : M} (hpq : ProjLe p q) (hqr : ProjLe q r) :
    ProjLe p r := by
  rw [projLe_iff, ← hpq.mul_eq, mul_assoc, hqr.mul_eq, hpq.mul_eq]

/-- Every corner element $p x p$ of a $*$-projection $p$ satisfies $p x p \le_{\mathrm{proj}} p$. -/
lemma projLe_corner [Semigroup M] [Star M] {p : M} (hp : IsStarProjection p) (x : M) :
    ProjLe (p * x * p) p := by
  rw [projLe_iff, mul_assoc (p * x) p p, hp.isIdempotentElem.eq]

/-- Partial order induced by $\le_{\mathrm{proj}}$ on the subtype $\mathcal{P}(M)$ of
$*$-projections in a $*$-semigroup. -/
@[instance_reducible]
def starProjectionPartialOrder (M : Type*) [Semigroup M] [StarMul M] :
    PartialOrder (starProjectionSet M) where
  le p q := ProjLe p.val q.val
  le_refl p := projLe_refl p.property
  le_trans _ _ _ hpq hqr := hpq.trans hqr
  le_antisymm p q hpq hqp := Subtype.ext (hpq.antisymm p.property q.property hqp)

/-- Ordering characterization for `StarProjection.starProjectionPartialOrder`. -/
@[simp, grind =]
lemma starProjectionPartialOrder_le_iff [Semigroup M] [StarMul M]
    {p q : starProjectionSet M} :
    @LE.le (starProjectionSet M) (starProjectionPartialOrder M).toLE p q ↔ ProjLe p.val q.val :=
  Iff.rfl

/-- For $p, q \in \mathcal{P}(M)$ with $p \le_{\mathrm{proj}} q$ in a non-unital $*$-ring, the
difference $q - p$ is a $*$-projection. -/
theorem ProjLe.isStarProjection_sub [NonUnitalNonAssocRing M] [StarRing M] {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ProjLe p q) :
    IsStarProjection (q - p) :=
  hp.sub_of_mul_eq_left hq hpq.mul_eq

/-- Right orthogonality $p(q - p) = 0$ for $p \in \mathcal{P}(M)$ with $p \le_{\mathrm{proj}} q$. -/
theorem ProjLe.mul_sub [NonUnitalNonAssocRing M] [Star M] {p q : M}
    (hp : IsStarProjection p) (hpq : ProjLe p q) : p * (q - p) = 0 := by
  rw [_root_.mul_sub, hpq.mul_eq, hp.isIdempotentElem.eq, sub_self]

/-- Left orthogonality $(q - p)p = 0$ for $p, q \in \mathcal{P}(M)$ with
$p \le_{\mathrm{proj}} q$. -/
theorem ProjLe.sub_mul [NonUnitalNonAssocRing M] [StarRing M] {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ProjLe p q) : (q - p) * p = 0 := by
  rw [_root_.sub_mul, hpq.mul_eq_right hp hq, hp.isIdempotentElem.eq, sub_self]

/-- Partial-isometry normalization: for $p, q \in \mathcal{P}(M)$ in a $*$-semigroup, if
$v^* v = p$ and $v v^* = q$, then $w \coloneqq q v p$ satisfies $w^* w = p$, $w w^* = q$,
$q w = w$, $w p = w$, and `IsStarPartialIsometry w`. -/
theorem normalized_partialIsometry_of_star_mul [Semigroup M] [StarMul M] {p q v : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hvp : star v * v = p) (hvq : v * star v = q) :
    star (q * v * p) * (q * v * p) = p ∧
      (q * v * p) * star (q * v * p) = q ∧
      q * (q * v * p) = q * v * p ∧
      (q * v * p) * p = q * v * p ∧
      IsStarPartialIsometry (q * v * p) := by
  have hqw : q * (q * v * p) = q * v * p := by
    rw [← mul_assoc q (q * v) p, ← mul_assoc q q v, hq.isIdempotentElem.eq]
  have hwp : (q * v * p) * p = q * v * p := by
    rw [mul_assoc (q * v) p p, hp.isIdempotentElem.eq]
  have hww1 : star (q * v * p) * (q * v * p) = p := by
    calc star (q * v * p) * (q * v * p)
        = p * (star v * ((q * q) * v)) * p := by
          simp only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, mul_assoc]
      _ = p * (star v * ((v * star v) * v)) * p := by rw [hq.isIdempotentElem.eq, ← hvq]
      _ = p * ((star v * v) * (star v * v)) * p := by simp only [mul_assoc]
      _ = p * (p * p) * p := by rw [hvp]
      _ = p := by rw [hp.isIdempotentElem.eq, hp.isIdempotentElem.eq, hp.isIdempotentElem.eq]
  have hww2 : (q * v * p) * star (q * v * p) = q := by
    calc (q * v * p) * star (q * v * p)
        = q * (v * ((p * p) * star v)) * q := by
          simp only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, mul_assoc]
      _ = q * (v * ((star v * v) * star v)) * q := by rw [hp.isIdempotentElem.eq, ← hvp]
      _ = q * ((v * star v) * (v * star v)) * q := by simp only [mul_assoc]
      _ = q * (q * q) * q := by rw [hvq]
      _ = q := by rw [hq.isIdempotentElem.eq, hq.isIdempotentElem.eq, hq.isIdempotentElem.eq]
  exact ⟨hww1, hww2, hqw, hwp, by rw [isStarPartialIsometry_iff, hww2, hqw]⟩

/-- Normalized partial-isometry witness $w \coloneqq q v p$ associated to a Murray–von Neumann
equivalence $p \sim_M q$. -/
noncomputable def MurrayVonNeumannEquiv.normalizedWitness [Mul M] [Star M] {p q : M}
    (h : MurrayVonNeumannEquiv p q) : M :=
  q * h.witness * p

/-- Definitional unfolding of `MurrayVonNeumannEquiv.normalizedWitness`. -/
lemma MurrayVonNeumannEquiv.normalizedWitness_def [Mul M] [Star M] {p q : M}
    (h : MurrayVonNeumannEquiv p q) : h.normalizedWitness = q * h.witness * p := rfl

/-- Source projection equation $w^* w = p$ for `MurrayVonNeumannEquiv.normalizedWitness`. -/
lemma MurrayVonNeumannEquiv.star_normalizedWitness_mul_self [Semigroup M] [StarMul M] {p q : M}
    (h : MurrayVonNeumannEquiv p q) (hp : IsStarProjection p) (hq : IsStarProjection q) :
    star h.normalizedWitness * h.normalizedWitness = p :=
  (normalized_partialIsometry_of_star_mul hp hq h.star_witness_mul_witness
    h.witness_mul_star_witness).1

/-- Range projection equation $w w^* = q$ for `MurrayVonNeumannEquiv.normalizedWitness`. -/
lemma MurrayVonNeumannEquiv.normalizedWitness_mul_star_self [Semigroup M] [StarMul M] {p q : M}
    (h : MurrayVonNeumannEquiv p q) (hp : IsStarProjection p) (hq : IsStarProjection q) :
    h.normalizedWitness * star h.normalizedWitness = q :=
  (normalized_partialIsometry_of_star_mul hp hq h.star_witness_mul_witness
    h.witness_mul_star_witness).2.1

/-- Left absorption $q w = w$ for `MurrayVonNeumannEquiv.normalizedWitness`. -/
lemma MurrayVonNeumannEquiv.left_mul_normalizedWitness [Semigroup M] [Star M] {p q : M}
    (h : MurrayVonNeumannEquiv p q) (hq : IsStarProjection q) :
    q * h.normalizedWitness = h.normalizedWitness := by
  rw [normalizedWitness_def, ← mul_assoc q (q * h.witness) p, ← mul_assoc q q h.witness,
    hq.isIdempotentElem.eq]

/-- Right absorption $w p = w$ for `MurrayVonNeumannEquiv.normalizedWitness`. -/
lemma MurrayVonNeumannEquiv.normalizedWitness_mul_right [Semigroup M] [Star M] {p q : M}
    (h : MurrayVonNeumannEquiv p q) (hp : IsStarProjection p) :
    h.normalizedWitness * p = h.normalizedWitness := by
  rw [normalizedWitness_def, mul_assoc (q * h.witness) p p, hp.isIdempotentElem.eq]

/-- For $p, q \in \mathcal{P}(M)$, `h.normalizedWitness` is a partial isometry in the sense of
`IsStarPartialIsometry`. -/
theorem MurrayVonNeumannEquiv.isPartialIsometry_normalizedWitness [Semigroup M] [StarMul M]
    {p q : M} (h : MurrayVonNeumannEquiv p q) (hp : IsStarProjection p) (hq : IsStarProjection q) :
    IsStarPartialIsometry h.normalizedWitness :=
  (normalized_partialIsometry_of_star_mul hp hq h.star_witness_mul_witness
    h.witness_mul_star_witness).2.2.2.2

/-- Reflexivity of Murray–von Neumann equivalence on $\mathcal{P}(M)$. -/
theorem murrayVonNeumannEquiv_refl [Mul M] [Star M] {p : M}
    (hp : IsStarProjection p) : MurrayVonNeumannEquiv p p :=
  ⟨p, by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq],
    by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]⟩

/-- Strict Murray–von Neumann subequivalence is irreflexive on $\mathcal{P}(M)$. -/
lemma projLt_irrefl [Mul M] [Star M] {p : M} (hp : IsStarProjection p) : ¬ ProjLt p p :=
  fun h ↦ h.not_murrayVonNeumannEquiv (murrayVonNeumannEquiv_refl hp)

/-- Symmetry of Murray–von Neumann equivalence in any type with involutive star. -/
theorem MurrayVonNeumannEquiv.symm [Mul M] [InvolutiveStar M] {p q : M}
    (h : MurrayVonNeumannEquiv p q) : MurrayVonNeumannEquiv q p := by
  rcases h with ⟨v, hvp, hvq⟩
  exact ⟨star v, by rw [star_star, hvq], by rw [star_star, hvp]⟩

/-- Symmetry equivalence $p \sim_M q \iff q \sim_M p$. -/
lemma murrayVonNeumannEquiv_comm [Mul M] [InvolutiveStar M] {p q : M} :
    MurrayVonNeumannEquiv p q ↔ MurrayVonNeumannEquiv q p :=
  ⟨MurrayVonNeumannEquiv.symm, MurrayVonNeumannEquiv.symm⟩

/-- Transitivity of Murray–von Neumann equivalence on $\mathcal{P}(M)$. -/
theorem MurrayVonNeumannEquiv.trans [Semigroup M] [StarMul M] {p q r : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hr : IsStarProjection r)
    (hpq : MurrayVonNeumannEquiv p q) (hqr : MurrayVonNeumannEquiv q r) :
    MurrayVonNeumannEquiv p r := by
  let w₁ := hpq.normalizedWitness
  let w₂ := hqr.normalizedWitness
  refine ⟨w₂ * w₁, ?_, ?_⟩
  · calc star (w₂ * w₁) * (w₂ * w₁)
        = star w₁ * ((star w₂ * w₂) * w₁) := by simp only [star_mul, mul_assoc]
      _ = star w₁ * (q * w₁) := by rw [hqr.star_normalizedWitness_mul_self hq hr]
      _ = p := by rw [hpq.left_mul_normalizedWitness hq, hpq.star_normalizedWitness_mul_self hp hq]
  · calc (w₂ * w₁) * star (w₂ * w₁)
        = w₂ * ((w₁ * star w₁) * star w₂) := by simp only [star_mul, mul_assoc]
      _ = (w₂ * q) * star w₂ := by rw [hpq.normalizedWitness_mul_star_self hp hq, ← mul_assoc]
      _ = r := by rw [hqr.normalizedWitness_mul_right hq, hqr.normalizedWitness_mul_star_self hq hr]

/-- Equivalence relation (`Setoid`) induced by $\sim_M$ on $\mathcal{P}(M)$. -/
def starProjectionSetoid (M : Type*) [Semigroup M] [StarMul M] :
    Setoid (starProjectionSet M) where
  r p q := MurrayVonNeumannEquiv p.val q.val
  iseqv := {
    refl := fun p ↦ murrayVonNeumannEquiv_refl p.property
    symm := fun h ↦ h.symm
    trans := fun {p q r} hpq hqr ↦ hpq.trans p.property q.property r.property hqr }

/-- A $*$-projection is Murray–von Neumann equivalent to $0$ iff it equals $0$. -/
@[simp, grind =]
lemma murrayVonNeumannEquiv_zero_left_iff [NonUnitalSemiring M] [StarRing M] {q : M}
    (hq : IsStarProjection q) : MurrayVonNeumannEquiv 0 q ↔ q = 0 := by
  refine ⟨fun ⟨v, hv0, hvq⟩ ↦ ?_, by rintro rfl; exact murrayVonNeumannEquiv_refl (.zero M)⟩
  calc q = q * q := hq.isIdempotentElem.eq.symm
    _ = v * ((star v * v) * star v) := by rw [← hvq]; simp only [mul_assoc]
    _ = 0 := by rw [hv0, zero_mul, mul_zero]

/-- A $*$-projection is Murray–von Neumann equivalent to $0$ on the right iff it equals $0$. -/
@[simp, grind =]
lemma murrayVonNeumannEquiv_zero_right_iff [NonUnitalSemiring M] [StarRing M] {p : M}
    (hp : IsStarProjection p) : MurrayVonNeumannEquiv p 0 ↔ p = 0 := by
  rw [murrayVonNeumannEquiv_comm, murrayVonNeumannEquiv_zero_left_iff hp]

/-- Murray–von Neumann equivalence implies subequivalence when the right-hand side is a
$*$-projection. -/
lemma MurrayVonNeumannEquiv.murrayVonNeumannSubequiv [Mul M] [Star M] {p q : M}
    (hq : IsStarProjection q) (h : MurrayVonNeumannEquiv p q) :
    MurrayVonNeumannSubequiv p q :=
  ⟨q, hq, projLe_refl hq, h⟩

/-- Projection range order $p \le_{\mathrm{proj}} q$ implies Murray–von Neumann subequivalence
$p \precsim_M q$ when $p$ is a $*$-projection. -/
lemma ProjLe.murrayVonNeumannSubequiv [Mul M] [Star M] {p q : M}
    (hp : IsStarProjection p) (h : ProjLe p q) :
    MurrayVonNeumannSubequiv p q :=
  ⟨p, hp, h, murrayVonNeumannEquiv_refl hp⟩

/-- Reflexivity of Murray–von Neumann subequivalence on $\mathcal{P}(M)$. -/
theorem murrayVonNeumannSubequiv_refl [Mul M] [Star M] {p : M}
    (hp : IsStarProjection p) : MurrayVonNeumannSubequiv p p :=
  (murrayVonNeumannEquiv_refl hp).murrayVonNeumannSubequiv hp

/-- A $*$-projection is Murray–von Neumann subequivalent to $0$ iff it equals $0$. -/
@[simp, grind =]
lemma murrayVonNeumannSubequiv_zero_right_iff [NonUnitalSemiring M] [StarRing M] {p : M}
    (hp : IsStarProjection p) : MurrayVonNeumannSubequiv p 0 ↔ p = 0 := by
  refine ⟨fun ⟨r, _, hr0, hpr⟩ ↦ ?_, by rintro rfl; exact murrayVonNeumannSubequiv_refl (.zero M)⟩
  have hr_eq : r = 0 := by rw [← hr0.mul_eq, mul_zero]
  exact (murrayVonNeumannEquiv_zero_right_iff hp).mp (hr_eq ▸ hpr)

/-- Transitivity of Murray–von Neumann subequivalence on $\mathcal{P}(M)$. -/
theorem MurrayVonNeumannSubequiv.trans [Semigroup M] [StarMul M] {p q s : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : MurrayVonNeumannSubequiv p q) (hqs : MurrayVonNeumannSubequiv q s) :
    MurrayVonNeumannSubequiv p s := by
  rcases hpq with ⟨r, hr, hrq, hpr⟩
  rcases hqs with ⟨t, ht, hts, hqt⟩
  let w := hqt.normalizedWitness
  let u := w * r
  have hu_init : star u * u = r := by
    calc star u * u = star r * ((star w * w) * r) := by simp only [u, star_mul, mul_assoc]
      _ = (r * q) * r := by
        rw [hr.isSelfAdjoint.star_eq, hqt.star_normalizedWitness_mul_self hq ht, ← mul_assoc]
      _ = r := by rw [hrq.mul_eq, hr.isIdempotentElem.eq]
  have hu_proj : IsStarProjection (u * star u) := by
    refine ⟨?_, IsSelfAdjoint.mul_star_self u⟩
    calc (u * star u) * (u * star u)
        = u * ((star u * u) * star u) := by simp only [mul_assoc]
      _ = w * (r * (r * (r * star w))) := by
          rw [hu_init]; simp only [u, star_mul, hr.isSelfAdjoint.star_eq, mul_assoc]
      _ = w * (r * (r * star w)) := by
          rw [← mul_assoc r r (r * star w), hr.isIdempotentElem.eq]
      _ = u * star u := by simp only [u, star_mul, hr.isSelfAdjoint.star_eq, mul_assoc]
  have hu_le_t : ProjLe (u * star u) t := by
    rw [projLe_iff]
    have hwt : star w * t = star w := by
      simpa only [star_mul, ht.isSelfAdjoint.star_eq] using
        congrArg star (hqt.left_mul_normalizedWitness ht)
    calc (u * star u) * t = u * (star r * (star w * t)) := by simp only [u, star_mul, mul_assoc]
      _ = u * star u := by rw [hwt, ← star_mul]
  exact ⟨u * star u, hu_proj, hu_le_t.trans hts,
    hpr.trans hp hr hu_proj ⟨u, hu_init, rfl⟩⟩

/-- Orthogonal additivity of Murray–von Neumann equivalence: if $p_1 p_2 = 0$, $q_1 q_2 = 0$,
$p_1 \sim_M q_1$, and $p_2 \sim_M q_2$ for $*$-projections $p_1, p_2, q_1, q_2 \in \mathcal{P}(M)$,
then $p_1 + p_2 \sim_M q_1 + q_2$. -/
theorem MurrayVonNeumannEquiv.add [NonUnitalSemiring M] [StarRing M] {p₁ p₂ q₁ q₂ : M}
    (hp₁ : IsStarProjection p₁) (hp₂ : IsStarProjection p₂)
    (hq₁ : IsStarProjection q₁) (hq₂ : IsStarProjection q₂)
    (hp : p₁ * p₂ = 0) (hq : q₁ * q₂ = 0)
    (h₁ : MurrayVonNeumannEquiv p₁ q₁) (h₂ : MurrayVonNeumannEquiv p₂ q₂) :
    MurrayVonNeumannEquiv (p₁ + p₂) (q₁ + q₂) := by
  let w₁ := h₁.normalizedWitness
  let w₂ := h₂.normalizedWitness
  have hw12_init : star w₁ * w₂ = 0 := by
    calc star w₁ * w₂ = star (q₁ * w₁) * (q₂ * w₂) := by
          rw [h₁.left_mul_normalizedWitness hq₁, h₂.left_mul_normalizedWitness hq₂]
      _ = star w₁ * ((q₁ * q₂) * w₂) := by
          simp only [star_mul, hq₁.isSelfAdjoint.star_eq, mul_assoc]
      _ = 0 := by rw [hq, zero_mul, mul_zero]
  have hw21_init : star w₂ * w₁ = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star hw12_init
  have hw12_fin : w₁ * star w₂ = 0 := by
    calc w₁ * star w₂ = (w₁ * p₁) * star (w₂ * p₂) := by
          rw [h₁.normalizedWitness_mul_right hp₁, h₂.normalizedWitness_mul_right hp₂]
      _ = w₁ * ((p₁ * p₂) * star w₂) := by
          simp only [star_mul, hp₂.isSelfAdjoint.star_eq, mul_assoc]
      _ = 0 := by rw [hp, zero_mul, mul_zero]
  have hw21_fin : w₂ * star w₁ = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star hw12_fin
  refine ⟨w₁ + w₂, ?_, ?_⟩
  · rw [star_add, add_mul, mul_add, mul_add, h₁.star_normalizedWitness_mul_self hp₁ hq₁,
      hw12_init, hw21_init, h₂.star_normalizedWitness_mul_self hp₂ hq₂, add_zero, zero_add]
  · rw [star_add, add_mul, mul_add, mul_add, h₁.normalizedWitness_mul_star_self hp₁ hq₁,
      hw12_fin, hw21_fin, h₂.normalizedWitness_mul_star_self hp₂ hq₂, add_zero, zero_add]

/-- Orthogonal additivity of Murray–von Neumann subequivalence: if $p_1 p_2 = 0$, $q_1 q_2 = 0$,
$p_1 \precsim_M q_1$, and $p_2 \precsim_M q_2$ for $*$-projections
$p_1, p_2, q_1, q_2 \in \mathcal{P}(M)$, then $p_1 + p_2 \precsim_M q_1 + q_2$. -/
theorem MurrayVonNeumannSubequiv.add [NonUnitalSemiring M] [StarRing M] {p₁ p₂ q₁ q₂ : M}
    (hp₁ : IsStarProjection p₁) (hp₂ : IsStarProjection p₂)
    (hq₁ : IsStarProjection q₁) (hq₂ : IsStarProjection q₂)
    (hp : p₁ * p₂ = 0) (hq : q₁ * q₂ = 0)
    (h₁ : MurrayVonNeumannSubequiv p₁ q₁) (h₂ : MurrayVonNeumannSubequiv p₂ q₂) :
    MurrayVonNeumannSubequiv (p₁ + p₂) (q₁ + q₂) := by
  rcases h₁ with ⟨r₁, hr₁, hr₁q₁, hp₁r₁⟩
  rcases h₂ with ⟨r₂, hr₂, hr₂q₂, hp₂r₂⟩
  have hq₂₁ : q₂ * q₁ = 0 := mul_eq_zero_symm_of_isStarProjection hq₁ hq₂ hq
  have hr₁₂ : r₁ * r₂ = 0 := by
    calc r₁ * r₂ = (r₁ * q₁) * (q₂ * r₂) := by rw [hr₁q₁.mul_eq, hr₂q₂.mul_eq_right hr₂ hq₂]
      _ = r₁ * ((q₁ * q₂) * r₂) := by simp only [mul_assoc]
      _ = 0 := by rw [hq, zero_mul, mul_zero]
  have hr_le : ProjLe (r₁ + r₂) (q₁ + q₂) := by
    rw [projLe_iff, add_mul, mul_add, mul_add, hr₁q₁.mul_eq, hr₂q₂.mul_eq]
    have hr₁q₂ : r₁ * q₂ = 0 := by rw [← hr₁q₁.mul_eq, mul_assoc, hq, mul_zero]
    have hr₂q₁ : r₂ * q₁ = 0 := by rw [← hr₂q₂.mul_eq, mul_assoc, hq₂₁, mul_zero]
    rw [hr₁q₂, hr₂q₁, add_zero, zero_add]
  exact ⟨r₁ + r₂, hr₁.add hr₂ hr₁₂, hr_le, hp₁r₁.add hp₁ hp₂ hr₁ hr₂ hp hr₁₂ hp₂r₂⟩

/-- Central $*$-projections preserve $*$-projections under multiplication in any $*$-semigroup. -/
lemma IsCentralStarProjection.isStarProjection_mul [Semigroup M] [StarMul M] {z p : M}
    (hz : IsCentralStarProjection z) (hp : IsStarProjection p) :
    IsStarProjection (z * p) where
  isIdempotentElem := by
    calc (z * p) * (z * p) = (z * z) * (p * p) := by
          rw [mul_assoc z p (z * p), ← mul_assoc p z p, hz.mul_comm p]
          simp only [mul_assoc]
      _ = z * p := by rw [hz.isStarProjection.isIdempotentElem.eq, hp.isIdempotentElem.eq]
  isSelfAdjoint := by
    rw [IsSelfAdjoint, star_mul, hp.isSelfAdjoint.star_eq,
      hz.isStarProjection.isSelfAdjoint.star_eq, hz.mul_comm p]

/-- Central-projection compatibility for Murray–von Neumann equivalence: if $z$ is a central
$*$-projection and $p \sim_M q$, then $z p \sim_M z q$. -/
theorem IsCentralStarProjection.murrayVonNeumannEquiv_mul [Semigroup M] [StarMul M] {z p q : M}
    (hz : IsCentralStarProjection z) (h : MurrayVonNeumannEquiv p q) :
    MurrayVonNeumannEquiv (z * p) (z * q) := by
  rcases h with ⟨v, hvp, hvq⟩
  refine ⟨z * v, ?_, ?_⟩
  · calc star (z * v) * (z * v)
        = star v * ((z * z) * v) := by
          rw [star_mul, hz.isStarProjection.isSelfAdjoint.star_eq]; simp only [mul_assoc]
      _ = (star v * z) * v := by rw [hz.isStarProjection.isIdempotentElem.eq, ← mul_assoc]
      _ = z * (star v * v) := by rw [hz.mul_comm (star v), mul_assoc]
      _ = z * p := by rw [hvp]
  · calc (z * v) * star (z * v)
        = z * ((v * star v) * z) := by
          rw [star_mul, hz.isStarProjection.isSelfAdjoint.star_eq]; simp only [mul_assoc]
      _ = z * (z * q) := by rw [hvq, hz.mul_comm q]
      _ = z * q := by rw [← mul_assoc, hz.isStarProjection.isIdempotentElem.eq]

/-- Central-projection compatibility for Murray–von Neumann subequivalence: if $z$ is a central
$*$-projection and $p \precsim_M q$, then $z p \precsim_M z q$. -/
theorem IsCentralStarProjection.murrayVonNeumannSubequiv_mul [Semigroup M] [StarMul M] {z p q : M}
    (hz : IsCentralStarProjection z) (h : MurrayVonNeumannSubequiv p q) :
    MurrayVonNeumannSubequiv (z * p) (z * q) := by
  rcases h with ⟨r, hr, hrq, hpr⟩
  refine ⟨z * r, hz.isStarProjection_mul hr, ?_, hz.murrayVonNeumannEquiv_mul hpr⟩
  rw [projLe_iff]
  calc (z * r) * (z * q) = (z * z) * (r * q) := by
        rw [mul_assoc z r (z * q), ← mul_assoc r z q, hz.mul_comm r]
        simp only [mul_assoc]
    _ = z * r := by rw [hz.isStarProjection.isIdempotentElem.eq, hrq.mul_eq]

/-- In any $*$-semigroup with zero satisfying `IsProperStar` ($x^* x = 0 \implies x = 0$), if $z$
is a central $*$-projection, $p \sim_M q$, and $z p = 0$, then $z q = 0$. -/
theorem IsCentralStarProjection.mul_eq_zero_of_murrayVonNeumannEquiv
    [SemigroupWithZero M] [StarMul M] [IsProperStar M] {z p q : M}
    (hz : IsCentralStarProjection z) (h : MurrayVonNeumannEquiv p q) (hzp : z * p = 0) :
    z * q = 0 := by
  rcases h with ⟨v, hvp, hvq⟩
  have hzv_sq : star (z * v) * (z * v) = 0 := by
    calc star (z * v) * (z * v)
        = star v * ((z * z) * v) := by
          rw [star_mul, hz.isStarProjection.isSelfAdjoint.star_eq]; simp only [mul_assoc]
      _ = z * (star v * v) := by
          rw [hz.isStarProjection.isIdempotentElem.eq, ← mul_assoc, hz.mul_comm (star v),
            mul_assoc]
      _ = 0 := by rw [hvp, hzp]
  have hzv : z * v = 0 := star_mul_self_eq_zero.mp hzv_sq
  rw [← hvq, ← mul_assoc, hzv, zero_mul]

/-- Equivalence $z p = 0 \iff z q = 0$ for a central $*$-projection $z$ and $p \sim_M q$ under
`IsProperStar`. -/
theorem IsCentralStarProjection.mul_eq_zero_iff_of_murrayVonNeumannEquiv
    [SemigroupWithZero M] [StarMul M] [IsProperStar M] {z p q : M}
    (hz : IsCentralStarProjection z) (h : MurrayVonNeumannEquiv p q) :
    z * p = 0 ↔ z * q = 0 :=
  ⟨hz.mul_eq_zero_of_murrayVonNeumannEquiv h, hz.mul_eq_zero_of_murrayVonNeumannEquiv h.symm⟩

/-- In a $C^*$-algebra $M$, if $z \in M$ is a central $*$-projection, $p \sim_M q$, and $z p = 0$,
then $z q = 0$. -/
theorem IsCentralStarProjection.cstar_mul_eq_zero_of_murrayVonNeumannEquiv [CStarAlgebra M]
    {z p q : M} (hz : IsCentralStarProjection z) (h : MurrayVonNeumannEquiv p q)
    (hzp : z * p = 0) : z * q = 0 :=
  hz.mul_eq_zero_of_murrayVonNeumannEquiv h hzp

end AlgebraicCalculus

/-! ### Finite, Infinite, Minimal, and Abelian Projections -/

section FiniteMinimalAbelian

variable {M : Type*}

/-- A projection $p \in \mathcal{P}(M)$ is Murray–von Neumann finite if every
$q \in \mathcal{P}(M)$ satisfying $q \le_{\mathrm{proj}} p$ and $p \sim_M q$ equals $p$. -/
def IsFiniteProjection [Mul M] [Star M] (p : M) : Prop :=
  IsStarProjection p ∧ ∀ q : M, IsStarProjection q → ProjLe q p → MurrayVonNeumannEquiv p q → q = p

/-- Definitional unfolding of `StarProjection.IsFiniteProjection`. -/
lemma isFiniteProjection_def [Mul M] [Star M] (p : M) :
    IsFiniteProjection p = (IsStarProjection p ∧
      ∀ q : M, IsStarProjection q → ProjLe q p → MurrayVonNeumannEquiv p q → q = p) := rfl

/-- Defining equivalence for `StarProjection.IsFiniteProjection`. -/
@[grind =]
lemma isFiniteProjection_iff [Mul M] [Star M] {p : M} :
    IsFiniteProjection p ↔ IsStarProjection p ∧
      ∀ q : M, IsStarProjection q → ProjLe q p → MurrayVonNeumannEquiv p q → q = p := Iff.rfl

/-- Every Murray–von Neumann finite projection is a $*$-projection. -/
lemma IsFiniteProjection.isStarProjection [Mul M] [Star M] {p : M}
    (hp : IsFiniteProjection p) : IsStarProjection p := hp.1

/-- Any $*$-projection `q ≤_proj p` Murray–von Neumann equivalent to a finite projection `p` equals
`p`. -/
lemma IsFiniteProjection.eq_of_projLe_of_equiv [Mul M] [Star M] {p q : M}
    (hp : IsFiniteProjection p) (hq : IsStarProjection q) (hqp : ProjLe q p)
    (heq : MurrayVonNeumannEquiv p q) : q = p :=
  hp.2 q hq hqp heq

/-- The zero projection is Murray–von Neumann finite. -/
@[simp]
lemma isFiniteProjection_zero [NonUnitalSemiring M] [StarRing M] : IsFiniteProjection (0 : M) :=
  ⟨.zero M, fun _ hq _ heq ↦ (murrayVonNeumannEquiv_zero_left_iff hq).mp heq⟩

/-- In any commutative multiplicative $*$-type, every $*$-projection is Murray–von Neumann
finite. -/
lemma isFiniteProjection_of_commMagma [CommMagma M] [Star M] {p : M}
    (hp : IsStarProjection p) : IsFiniteProjection p :=
  ⟨hp, fun _ _ _ ⟨v, hv1, hv2⟩ ↦ by rw [← hv2, mul_comm, hv1]⟩

/-- A projection $p \in \mathcal{P}(M)$ is Murray–von Neumann infinite if $p$ is a $*$-projection
that is not finite. -/
def IsInfiniteProjection [Mul M] [Star M] (p : M) : Prop :=
  IsStarProjection p ∧ ¬ IsFiniteProjection p

/-- Definitional unfolding of `StarProjection.IsInfiniteProjection`. -/
lemma isInfiniteProjection_def [Mul M] [Star M] (p : M) :
    IsInfiniteProjection p = (IsStarProjection p ∧ ¬ IsFiniteProjection p) := rfl

/-- Defining equivalence for `StarProjection.IsInfiniteProjection`. -/
@[grind =]
lemma isInfiniteProjection_iff [Mul M] [Star M] {p : M} :
    IsInfiniteProjection p ↔ IsStarProjection p ∧ ¬ IsFiniteProjection p := Iff.rfl

/-- Every Murray–von Neumann infinite projection is a $*$-projection. -/
lemma IsInfiniteProjection.isStarProjection [Mul M] [Star M] {p : M}
    (hp : IsInfiniteProjection p) : IsStarProjection p := hp.1

/-- A Murray–von Neumann infinite projection is not finite. -/
lemma IsInfiniteProjection.not_isFiniteProjection [Mul M] [Star M] {p : M}
    (hp : IsInfiniteProjection p) : ¬ IsFiniteProjection p := hp.2

/-- A Murray–von Neumann finite projection is not infinite. -/
lemma IsFiniteProjection.not_isInfiniteProjection [Mul M] [Star M] {p : M}
    (hp : IsFiniteProjection p) : ¬ IsInfiniteProjection p := fun h ↦ h.2 hp

/-- A $*$-projection `p` is infinite if and only if it is Murray–von Neumann equivalent to a proper
subprojection `q ≤_proj p`, `q ≠ p`. -/
lemma isInfiniteProjection_iff_exists [Mul M] [Star M] {p : M} :
    IsInfiniteProjection p ↔
      IsStarProjection p ∧
        ∃ q : M, IsStarProjection q ∧ ProjLe q p ∧ MurrayVonNeumannEquiv p q ∧ q ≠ p := by
  rw [isInfiniteProjection_iff, isFiniteProjection_iff]
  refine ⟨fun ⟨hp, hnot⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, q, hq, hqp, heq, hne⟩ ↦
    ⟨hp, fun h ↦ hne (h.2 q hq hqp heq)⟩⟩
  push Not at hnot
  exact hnot hp

/-- A unital multiplicative $*$-type $M$ is projection-finite if $1_M$ is Murray–von Neumann
finite. -/
def IsProjectionFinite (M : Type*) [Mul M] [Star M] [One M] : Prop :=
  IsFiniteProjection (1 : M)

/-- Definitional unfolding of `StarProjection.IsProjectionFinite`. -/
lemma isProjectionFinite_def (M : Type*) [Mul M] [Star M] [One M] :
    IsProjectionFinite M = IsFiniteProjection (1 : M) := rfl

/-- Defining equivalence for `StarProjection.IsProjectionFinite`. -/
@[grind =]
lemma isProjectionFinite_iff [Mul M] [Star M] [One M] :
    IsProjectionFinite M ↔ IsFiniteProjection (1 : M) := Iff.rfl

/-- A projection $p \in \mathcal{P}(M)$ is minimal if $p \ne 0$ and every $q \in \mathcal{P}(M)$
satisfying $q \le_{\mathrm{proj}} p$ satisfies $q = 0$ or $q = p$. -/
def IsMinimalProjection [Mul M] [Star M] [Zero M] (p : M) : Prop :=
  p ≠ 0 ∧ IsStarProjection p ∧ ∀ q : M, IsStarProjection q → ProjLe q p → q = 0 ∨ q = p

/-- Definitional unfolding of `StarProjection.IsMinimalProjection`. -/
lemma isMinimalProjection_def [Mul M] [Star M] [Zero M] (p : M) :
    IsMinimalProjection p = (p ≠ 0 ∧ IsStarProjection p ∧
      ∀ q : M, IsStarProjection q → ProjLe q p → q = 0 ∨ q = p) := rfl

/-- Defining equivalence for `StarProjection.IsMinimalProjection`. -/
@[grind =]
lemma isMinimalProjection_iff [Mul M] [Star M] [Zero M] {p : M} :
    IsMinimalProjection p ↔ p ≠ 0 ∧ IsStarProjection p ∧
      ∀ q : M, IsStarProjection q → ProjLe q p → q = 0 ∨ q = p := Iff.rfl

/-- Every minimal projection is nonzero. -/
lemma IsMinimalProjection.ne_zero [Mul M] [Star M] [Zero M] {p : M}
    (hp : IsMinimalProjection p) : p ≠ 0 := hp.1

/-- Every minimal projection is a $*$-projection. -/
lemma IsMinimalProjection.isStarProjection [Mul M] [Star M] [Zero M] {p : M}
    (hp : IsMinimalProjection p) : IsStarProjection p := hp.2.1

/-- Any $*$-projection `q ≤_proj p` below a minimal projection `p` equals `0` or `p`. -/
lemma IsMinimalProjection.eq_zero_or_eq_of_projLe [Mul M] [Star M] [Zero M] {p q : M}
    (hp : IsMinimalProjection p) (hq : IsStarProjection q) (hqp : ProjLe q p) : q = 0 ∨ q = p :=
  hp.2.2 q hq hqp

/-- Every $*$-projection in the corner `p * M * p` of a minimal projection `p` equals `0` or `p`. -/
lemma IsMinimalProjection.corner_eq_zero_or_eq_of_isStarProjection [Semigroup M] [Star M] [Zero M]
    {p x : M} (hp : IsMinimalProjection p) (hx : IsStarProjection (p * x * p)) :
    p * x * p = 0 ∨ p * x * p = p :=
  hp.eq_zero_or_eq_of_projLe hx (projLe_corner hp.isStarProjection x)

/-- A multiplicative $*$-type $M$ with zero is diffuse if it contains no minimal projections. -/
def IsDiffuse (M : Type*) [Mul M] [Star M] [Zero M] : Prop :=
  ∀ p : M, ¬ IsMinimalProjection p

/-- Definitional unfolding of `StarProjection.IsDiffuse`. -/
lemma isDiffuse_def (M : Type*) [Mul M] [Star M] [Zero M] :
    IsDiffuse M = (∀ p : M, ¬ IsMinimalProjection p) := rfl

/-- Defining equivalence for `StarProjection.IsDiffuse`. -/
@[grind =]
lemma isDiffuse_iff [Mul M] [Star M] [Zero M] :
    IsDiffuse M ↔ ∀ p : M, ¬ IsMinimalProjection p := Iff.rfl

/-- Existence of a minimal projection witnesses that `M` is not diffuse. -/
lemma not_isDiffuse_of_isMinimalProjection [Mul M] [Star M] [Zero M] {p : M}
    (hp : IsMinimalProjection p) : ¬ IsDiffuse M :=
  fun h ↦ h p hp

/-- A projection $p \in \mathcal{P}(M)$ is abelian if $(p x p)(p y p) = (p y p)(p x p)$ for all
$x, y \in M$. -/
def IsAbelianProjection [Mul M] [Star M] (p : M) : Prop :=
  IsStarProjection p ∧ ∀ x y : M, (p * x * p) * (p * y * p) = (p * y * p) * (p * x * p)

/-- Definitional unfolding of `StarProjection.IsAbelianProjection`. -/
lemma isAbelianProjection_def [Mul M] [Star M] (p : M) :
    IsAbelianProjection p = (IsStarProjection p ∧
      ∀ x y : M, (p * x * p) * (p * y * p) = (p * y * p) * (p * x * p)) := rfl

/-- Defining equivalence for `StarProjection.IsAbelianProjection`. -/
@[grind =]
lemma isAbelianProjection_iff [Mul M] [Star M] {p : M} :
    IsAbelianProjection p ↔ IsStarProjection p ∧
      ∀ x y : M, (p * x * p) * (p * y * p) = (p * y * p) * (p * x * p) := Iff.rfl

/-- Every abelian projection is a $*$-projection. -/
lemma IsAbelianProjection.isStarProjection [Mul M] [Star M] {p : M}
    (hp : IsAbelianProjection p) : IsStarProjection p := hp.1

/-- Corner elements `p * x * p` and `p * y * p` commute for an abelian projection `p`. -/
lemma IsAbelianProjection.corner_mul_comm [Mul M] [Star M] {p : M}
    (hp : IsAbelianProjection p) (x y : M) :
    (p * x * p) * (p * y * p) = (p * y * p) * (p * x * p) :=
  hp.2 x y

/-- The zero projection is abelian. -/
@[simp]
lemma isAbelianProjection_zero [NonUnitalNonAssocSemiring M] [StarAddMonoid M] :
    IsAbelianProjection (0 : M) :=
  ⟨.zero M, fun _ _ ↦ by simp⟩

end FiniteMinimalAbelian

end StarProjection

/-! ### Spatial Hilbert-Space Bridge and Diffuse Witness -/

namespace Submodule

open StarProjection

section OrthogonalProjections

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- For subspaces $U, V \le \mathcal{H}$ admitting orthogonal projections,
$P_U \le_{\mathrm{proj}} P_V$ holds if and only if $U \le V$. -/
@[simp, grind =]
theorem projLe_starProjection_iff {U V : Submodule 𝕜 H}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] :
    ProjLe U.starProjection V.starProjection ↔ U ≤ V := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ U.starProjection_comp_starProjection_of_le h⟩
  rw [← V.starProjection_eq_self_iff]
  refine ext_inner_right 𝕜 fun y ↦ ?_
  have hcomp : ∀ z : H, U.starProjection (V.starProjection z) = U.starProjection z :=
    fun z ↦ DFunLike.congr_fun h.mul_eq z
  have hxU : U.starProjection x = x := U.starProjection_eq_self_iff.mpr hx
  calc ⟪V.starProjection x, y⟫_𝕜
      = ⟪x, V.starProjection y⟫_𝕜 := V.inner_starProjection_left_eq_right x y
    _ = ⟪U.starProjection x, V.starProjection y⟫_𝕜 := by rw [hxU]
    _ = ⟪x, U.starProjection (V.starProjection y)⟫_𝕜 :=
        U.inner_starProjection_left_eq_right x (V.starProjection y)
    _ = ⟪x, U.starProjection y⟫_𝕜 := by rw [hcomp y]
    _ = ⟪U.starProjection x, y⟫_𝕜 := (U.inner_starProjection_left_eq_right x y).symm
    _ = ⟪x, y⟫_𝕜 := by rw [hxU]

/-- For subspaces $U, V \le \mathcal{H}$ admitting orthogonal projections, $P_U P_V = 0$ holds if
and only if $U \le V^\perp$ ($U \perp V$). -/
theorem starProjection_mul_starProjection_eq_zero_iff {U V : Submodule 𝕜 H}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] :
    U.starProjection * V.starProjection = 0 ↔ U ≤ Vᗮ :=
  U.starProjection_comp_starProjection_eq_zero_iff.trans Submodule.isOrtho_iff_le

end OrthogonalProjections

end Submodule

namespace Int

open StarProjection

/-- The non-unital $*$-subalgebra $2\mathbb{Z} \subseteq \mathbb{Z}$ of even integers. -/
def evenStarSubalgebra : NonUnitalStarSubalgebra ℤ ℤ where
  carrier := {k : ℤ | ∃ m : ℤ, 2 * m = k}
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, mul_add 2 a b⟩
  zero_mem' := ⟨0, mul_zero 2⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * (2 * b), by lia⟩
  smul_mem' := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, by dsimp [smul_eq_mul]; lia⟩
  star_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩

/-- Membership characterization for `Int.evenStarSubalgebra`. -/
@[simp, grind =]
lemma mem_evenStarSubalgebra_iff {k : ℤ} :
    k ∈ evenStarSubalgebra ↔ ∃ m : ℤ, 2 * m = k := Iff.rfl

/-- The non-unital $*$-subalgebra $2\mathbb{Z}$ is nontrivial ($0 \ne 2$). -/
instance instNontrivialEvenStarSubalgebra : Nontrivial evenStarSubalgebra :=
  ⟨⟨0, ⟨0, mul_zero 2⟩⟩, ⟨2, ⟨1, mul_one 2⟩⟩,
    fun h ↦ by cases (congrArg Subtype.val h : (0 : ℤ) = 2)⟩

/-- Positive `[Nontrivial]` witness for `IsDiffuse` on the non-unital $*$-ring $2\mathbb{Z}$,
whose only idempotent is $0$. -/
theorem isDiffuse_evenStarSubalgebra : IsDiffuse evenStarSubalgebra := by
  rintro ⟨k, m, rfl⟩ hp
  have hidem : (2 * m) * (2 * m) = 2 * m :=
    congrArg Subtype.val hp.isStarProjection.isIdempotentElem.eq
  have hm0 : m = 0 := by
    rcases mul_eq_zero.mp (by linear_combination hidem : m * (4 * m - 2) = 0) with hm | hlin
    · exact hm
    · omega
  exact hp.ne_zero (Subtype.ext (by simp [hm0]))

end Int
