module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.GroupTheory.Index
public import TauCeti.RingTheory.Finiteness.LocallyFinite

/-!
# Monoid-Finite Vectors, Locally Finite Actions, and Endomorphism-Finite Trajectories

This module develops the finiteness theory of monoid actions and linear endomorphisms on modules
over semirings, rings, and Noetherian commutative rings, connecting directly to
`TauCeti.IsLocallyFiniteModule`:

1. **Monoid-finite vectors and locally finite actions (`PaperLib.Module.IsMonoidFinite`,
   `PaperLib.Module.monoidFiniteSubmodule`, `PaperLib.Module.IsLocallyFiniteAction`)**:
   orbit-span finite generation, equivariant linear maps and equivalences, and automatic local
   finiteness on Noetherian modules.
2. **Algebra-module equivalence (`PaperLib.Submodule.restrictScalars_span_singleton_eq_span_range`,
   `PaperLib.Module.isMonoidFinite_algebra_iff`,
   `PaperLib.Module.isLocallyFiniteAction_algebra_iff`,
   `PaperLib.Module.isLocallyFiniteAction_iff_monoidAlgebra`)**: equality of
   `(Submodule.span A {v}).restrictScalars k` with the `k`-span of `{a • v | a : A}`, identifying
   locally finite `A`-actions and `G`-actions with `TauCeti.IsLocallyFiniteModule`.
3. **Noetherian invariant submodules and subgroup decompositions**: characterization via finitely
   generated `A`-invariant submodules and reduction along `G = S H₂ H₁ H₃` and finite-index joins.
4. **Endomorphism-finite trajectories (`PaperLib.LinearMap.IsEndoFinite`,
   `PaperLib.LinearMap.endoFiniteSubmodule`)**: power-submonoid equivalence, truncated span and
   linear recurrence criteria, Noetherian `t`-invariance, and nontrivial witnesses on `ℤ × ℤ`,
   `ℕ →₀ ℤ`, and `LaurentPolynomial ℤ`.

## Main declarations

- `PaperLib.Module.IsMonoidFinite`, `PaperLib.Module.monoidFiniteSubmodule`,
  `PaperLib.Module.IsLocallyFiniteAction`,
  `PaperLib.Module.instIsLocallyFiniteActionOfIsNoetherian`: monoid-finite vectors and locally
  finite actions.
- `PaperLib.Submodule.restrictScalars_span_singleton_eq_span_range`,
  `PaperLib.Module.isMonoidFinite_algebra_iff`,
  `PaperLib.Module.isLocallyFiniteAction_algebra_iff`,
  `PaperLib.Module.isLocallyFiniteAction_iff_monoidAlgebra`: orbit-span scalar restriction and
  equivalence with `TauCeti.IsLocallyFiniteModule`.
- `PaperLib.Module.isMonoidFinite_iff_exists_fg_invariant`,
  `PaperLib.Module.mem_monoidFiniteSubmodule_iff`,
  `PaperLib.Module.isMonoidFinite_iff_of_finset_mul_subgroup`,
  `PaperLib.Module.isMonoidFinite_iff_of_finiteIndex_sup`: Noetherian invariance and subgroup
  reductions.
- `PaperLib.LinearMap.IsEndoFinite`, `PaperLib.LinearMap.endoFiniteSubmodule`,
  `PaperLib.LinearMap.isEndoFinite_iff_exists_finset_range_span`,
  `PaperLib.LinearMap.isEndoFinite_iff_exists_pow_eq_sum`,
  `PaperLib.LinearMap.isEndoFinite_iff_exists_pos_pow_eq_sum`,
  `PaperLib.LinearMap.isEndoFinite_iff_exists_fg_invariant`: endomorphism-finite vectors and
  recurrences.
- `PaperLib.LaurentPolynomial.shiftEndo`,
  `PaperLib.LaurentPolynomial.not_isEndoFinite_shiftEndo_T_zero`: Laurent shift endomorphism and
  non-finiteness of `T 0`.

## References

- T. Y. Lam, *Lectures on Modules and Rings*, Springer, 1999,
  `doi:10.1007/978-1-4612-0525-8`.
- Serge Lang, *Algebra*, Springer, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
-/

public section

namespace PaperLib

/-! ### 1. Monoid-finite vectors and locally finite actions -/

namespace Module

section Semiring

variable (R A : Type*) {V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [SMul A V]

/-- An element $v \in V$ is *$A$-finite over $R$* (`PaperLib.Module.IsMonoidFinite R A v`) if
the $R$-submodule $\mathrm{span}_R\{a \cdot v \mid a \in A\} \le V$ is finitely generated over
$R$. -/
@[expose] def IsMonoidFinite (v : V) : Prop :=
  (Submodule.span R (Set.range fun a : A ↦ a • v)).FG

/-- Explicit definitional unfolding of `PaperLib.Module.IsMonoidFinite`. -/
lemma isMonoidFinite_def (v : V) :
    IsMonoidFinite R A v = (Submodule.span R (Set.range fun a : A ↦ a • v)).FG := rfl

variable {R A} in
/-- An element $v \in V$ is $A$-finite over $R$ if and only if
$\mathrm{span}_R\{a \cdot v \mid a \in A\}$ is finitely generated over $R$. -/
@[grind =] lemma isMonoidFinite_iff {v : V} :
    IsMonoidFinite R A v ↔ (Submodule.span R (Set.range fun a : A ↦ a • v)).FG := Iff.rfl

variable {R A} in
/-- Every element $v \in V$ with finite $A$-orbit $\{a \cdot v \mid a \in A\}$ is $A$-finite. -/
lemma IsMonoidFinite.of_finite_orbit {v : V} (hv : (Set.range fun a : A ↦ a • v).Finite) :
    IsMonoidFinite R A v := Submodule.fg_span hv

variable (V) in
/-- The *$A$-finite submodule* $V^{A\text{-}\mathrm{fin}} \le V$ generated over $R$ by the
$A$-finite elements of $V$. -/
@[expose] def monoidFiniteSubmodule : Submodule R V :=
  Submodule.span R {v : V | IsMonoidFinite R A v}

variable (V) in
/-- Explicit definitional unfolding of `PaperLib.Module.monoidFiniteSubmodule`. -/
lemma monoidFiniteSubmodule_def :
    monoidFiniteSubmodule R A V = Submodule.span R {v : V | IsMonoidFinite R A v} := rfl

variable {R A} in
/-- Every $A$-finite element $v \in V$ belongs to `PaperLib.Module.monoidFiniteSubmodule R A V`.
-/
lemma IsMonoidFinite.mem_monoidFiniteSubmodule {v : V} (hv : IsMonoidFinite R A v) :
    v ∈ monoidFiniteSubmodule R A V := Submodule.subset_span hv

variable {R A} in
/-- The $A$-finite submodule `PaperLib.Module.monoidFiniteSubmodule R A V` is contained in $M$ if
and only if every $A$-finite vector of $V$ lies in $M$. -/
@[grind =] lemma monoidFiniteSubmodule_le_iff {M : Submodule R V} :
    monoidFiniteSubmodule R A V ≤ M ↔ ∀ v : V, IsMonoidFinite R A v → v ∈ M := Submodule.span_le

variable (V) in
/-- The action of $A$ on an $R$-module $V$ is *locally finite over $R$*
(`PaperLib.Module.IsLocallyFiniteAction R A V`) if every element $v \in V$ is $A$-finite over
$R$. -/
class IsLocallyFiniteAction : Prop where
  /-- Every vector in $V$ is $A$-finite over $R$. -/
  isMonoidFinite (v : V) : IsMonoidFinite R A v

variable {R A} in
/-- The action of $A$ on $V$ is locally finite over $R$ if and only if every $v \in V$ is
$A$-finite over $R$. -/
@[grind =] lemma isLocallyFiniteAction_iff :
    IsLocallyFiniteAction R A V ↔ ∀ v : V, IsMonoidFinite R A v :=
  ⟨fun h ↦ h.isMonoidFinite, fun h ↦ ⟨h⟩⟩

variable (V) in
/-- Under a locally finite action of $A$ on $V$ over $R$, $V^{A\text{-}\mathrm{fin}} = \top$. -/
lemma IsLocallyFiniteAction.monoidFiniteSubmodule_eq_top [IsLocallyFiniteAction R A V] :
    monoidFiniteSubmodule R A V = ⊤ :=
  Submodule.eq_top_iff'.mpr fun v ↦
    (IsLocallyFiniteAction.isMonoidFinite v).mem_monoidFiniteSubmodule

variable {R A} in
/-- An action in which every element has a finite orbit is locally finite over $R$. -/
lemma isLocallyFiniteAction_of_forall_finite_orbit
    (h : ∀ v : V, (Set.range fun a : A ↦ a • v).Finite) : IsLocallyFiniteAction R A V :=
  ⟨fun v ↦ IsMonoidFinite.of_finite_orbit (h v)⟩

variable {R A} in
/-- Every trivial action ($a \cdot v = v$ for all $a \in A$ and $v \in V$) is locally finite. -/
lemma isLocallyFiniteAction_of_trivial (h : ∀ (a : A) (v : V), a • v = v) :
    IsLocallyFiniteAction R A V :=
  isLocallyFiniteAction_of_forall_finite_orbit fun v ↦
    (Set.finite_singleton v).subset <| by rintro _ ⟨a, rfl⟩; exact h a v

/-- Whenever $V$ is a Noetherian $R$-module, every element $v \in V$ is $A$-finite over $R$. -/
theorem isMonoidFinite_of_isNoetherian [IsNoetherian R V] (v : V) : IsMonoidFinite R A v :=
  IsNoetherian.noetherian _

variable {R A} in
/-- Whenever $V$ is a Noetherian $R$-module, every action of $A$ on $V$ is locally finite. -/
instance instIsLocallyFiniteActionOfIsNoetherian [IsNoetherian R V] :
    IsLocallyFiniteAction R A V := ⟨isMonoidFinite_of_isNoetherian R A⟩

end Semiring

/-- For a monoid action of $A$ on $V$, $A$-finiteness of $v$ is equivalent to finite generation of
the $R$-span of its orbit `MulAction.orbit A v`. -/
lemma isMonoidFinite_iff_orbit {R A V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [Monoid A] [MulAction A V] {v : V} :
    IsMonoidFinite R A v ↔ (Submodule.span R (MulAction.orbit A v)).FG := Iff.rfl

/-- If the action of $A$ fixes $0 \in V$, then $0$ is $A$-finite over $R$. -/
lemma IsMonoidFinite.zero (R A : Type*) {V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [SMulZeroClass A V] : IsMonoidFinite R A (0 : V) :=
  IsMonoidFinite.of_finite_orbit <|
    (Set.finite_singleton (0 : V)).subset <| by rintro _ ⟨a, rfl⟩; exact smul_zero a

section EquivariantMap

variable {R A V W : Type*} [Semiring R]
  [AddCommMonoid V] [Module R V] [SMul A V] [AddCommMonoid W] [Module R W] [SMul A W]

/-- Any $A$-equivariant $R$-linear map $f : V \to_R W$ preserves $A$-finiteness. -/
lemma IsMonoidFinite.map {v : V} (hv : IsMonoidFinite R A v) (f : V →ₗ[R] W)
    (hf : ∀ (a : A) (x : V), f (a • x) = a • f x) : IsMonoidFinite R A (f v) := by
  rw [isMonoidFinite_iff] at hv ⊢
  have hmap : Submodule.span R (Set.range fun a : A ↦ a • f v) =
      (Submodule.span R (Set.range fun a : A ↦ a • v)).map f := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span R ∘ Set.range) (funext fun a ↦ (hf a v).symm)
  rw [hmap]; exact hv.map f

/-- Any $A$-equivariant $R$-linear map $f : V \to_R W$ maps $V^{A\text{-}\mathrm{fin}}$ into
$W^{A\text{-}\mathrm{fin}}$. -/
lemma monoidFiniteSubmodule_map_le (f : V →ₗ[R] W)
    (hf : ∀ (a : A) (x : V), f (a • x) = a • f x) :
    (monoidFiniteSubmodule R A V).map f ≤ monoidFiniteSubmodule R A W := by
  rw [Submodule.map_le_iff_le_comap, monoidFiniteSubmodule_le_iff]
  exact fun _ hv ↦ (hv.map f hf).mem_monoidFiniteSubmodule

end EquivariantMap


/-- Over a commutative semiring $R$, commuting $R$-scalars preserve $A$-finiteness. -/
lemma IsMonoidFinite.smul {R A V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    [SMul A V] [SMulCommClass R A V] (r : R) {v : V} (hv : IsMonoidFinite R A v) :
    IsMonoidFinite R A (r • v) :=
  hv.map (LinearMap.lsmul R V r) fun a x ↦ smul_comm r a x

/-- Over a ring $R$, commuting $R$-scalars ensure negation preserves $A$-finiteness. -/
lemma IsMonoidFinite.neg {R A V : Type*} [Ring R] [AddCommGroup V] [Module R V] [SMul A V]
    [SMulCommClass R A V] {v : V} (hv : IsMonoidFinite R A v) : IsMonoidFinite R A (-v) := by
  refine hv.map (-LinearMap.id) fun a x ↦ ?_
  simp only [LinearMap.neg_apply, LinearMap.id_apply]
  rw [← neg_one_smul R (a • x), smul_comm (-1 : R) a x, neg_one_smul]

end Module

namespace LinearEquiv

section EquivariantEquiv

variable {R A V W : Type*} [Semiring R]
  [AddCommMonoid V] [Module R V] [SMul A V] [AddCommMonoid W] [Module R W] [SMul A W]

/-- Any $A$-equivariant $R$-linear equivalence $e : V \simeq_R W$ preserves and reflects
$A$-finiteness. -/
lemma isMonoidFinite_iff (e : V ≃ₗ[R] W)
    (he : ∀ (a : A) (x : V), e (a • x) = a • e x) {v : V} :
    Module.IsMonoidFinite R A (e v) ↔ Module.IsMonoidFinite R A v := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv.map e.toLinearMap he⟩
  have hsymm : ∀ (a : A) (y : W), e.symm (a • y) = a • e.symm y := fun a y ↦
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  simpa using hv.map e.symm.toLinearMap hsymm

/-- Any $A$-equivariant $R$-linear equivalence $e : V \simeq_R W$ preserves and reflects local
finiteness of the $A$-action over $R$. -/
lemma isLocallyFiniteAction_iff (e : V ≃ₗ[R] W)
    (he : ∀ (a : A) (x : V), e (a • x) = a • e x) :
    Module.IsLocallyFiniteAction R A V ↔ Module.IsLocallyFiniteAction R A W := by
  rw [Module.isLocallyFiniteAction_iff, Module.isLocallyFiniteAction_iff]
  refine ⟨fun h w ↦ ?_, fun h v ↦ (LinearEquiv.isMonoidFinite_iff e he).mp (h (e v))⟩
  have hw := h (e.symm w)
  rwa [← LinearEquiv.isMonoidFinite_iff e he, e.apply_symm_apply] at hw

end EquivariantEquiv

end LinearEquiv


/-! ### 2. Bridge to `TauCeti.IsLocallyFiniteModule` -/

namespace Submodule

/-- Over a commutative semiring $k$ and a $k$-algebra $A$, for any compatible $A$-module $M$ and
$v \in M$, `(Submodule.span A {v}).restrictScalars k` coincides with the $k$-span of the $A$-orbit
$\{a \cdot v \mid a \in A\}$. -/
theorem restrictScalars_span_singleton_eq_span_range (k A : Type*) {M : Type*}
    [CommSemiring k] [Semiring A] [Algebra k A] [AddCommMonoid M] [Module k M] [Module A M]
    [IsScalarTower k A M] (v : M) :
    (Submodule.span A {v}).restrictScalars k =
      Submodule.span k (Set.range fun a : A ↦ a • v) := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨a, rfl⟩; exact Submodule.subset_span ⟨a, rfl⟩
  · rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩
    exact Submodule.smul_mem (Submodule.span A {v}) a (Submodule.mem_span_singleton_self v)

end Submodule

namespace Module

section AlgebraBridge

/-- For a compatible $A$-module $M$ over a $k$-algebra $A$ over a commutative ring $k$, $v \in M$ is
$A$-finite over $k$ iff $\mathrm{span}_A\{v\}$ is finitely generated over $k$. -/
theorem isMonoidFinite_algebra_iff {k A M : Type*} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] {v : M} :
    IsMonoidFinite k A v ↔ Module.Finite k (Submodule.span A {v}) := by
  rw [isMonoidFinite_iff, Submodule.finite_iff_fg_restrictScalars,
    Submodule.restrictScalars_span_singleton_eq_span_range]

/-- For a compatible $A$-module $M$ over a $k$-algebra $A$ over a commutative ring $k$, the action
of $A$ on $M$ is locally finite over $k$ iff `TauCeti.IsLocallyFiniteModule k A M`. -/
theorem isLocallyFiniteAction_algebra_iff {k A M : Type*} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] :
    IsLocallyFiniteAction k A M ↔ TauCeti.IsLocallyFiniteModule k A M := by
  rw [isLocallyFiniteAction_iff, TauCeti.isLocallyFiniteModule_iff]
  refine forall_congr' fun v ↦ ?_
  rw [isMonoidFinite_iff, Submodule.restrictScalars_span_singleton_eq_span_range]

/-- For a monoid $G$ acting on a $k$-module $M$ over a commutative ring $k$, if a compatible
$k[G]$-module structure extends the $G$-action via `MonoidAlgebra.of k G g • v = g • v`, then the
$G$-action is locally finite over $k$ iff `TauCeti.IsLocallyFiniteModule k (MonoidAlgebra k G) M`.
-/
theorem isLocallyFiniteAction_iff_monoidAlgebra {k G M : Type*} [CommRing k] [Monoid G]
    [AddCommGroup M] [Module k M] [SMul G M] [Module (MonoidAlgebra k G) M]
    [IsScalarTower k (MonoidAlgebra k G) M]
    (hsmul : ∀ (g : G) (v : M), MonoidAlgebra.of k G g • v = g • v) :
    IsLocallyFiniteAction k G M ↔ TauCeti.IsLocallyFiniteModule k (MonoidAlgebra k G) M := by
  rw [← isLocallyFiniteAction_algebra_iff, isLocallyFiniteAction_iff, isLocallyFiniteAction_iff]
  refine forall_congr' fun v ↦ ?_
  rw [isMonoidFinite_iff, isMonoidFinite_iff]
  have hspan : Submodule.span k (Set.range fun g : G ↦ g • v) =
      Submodule.span k (Set.range fun f : MonoidAlgebra k G ↦ f • v) := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span ⟨MonoidAlgebra.of k G g, hsmul g v⟩
    · rw [Submodule.span_le]; rintro _ ⟨f, rfl⟩
      refine MonoidAlgebra.induction_on
        (motive := fun f ↦ f • v ∈ Submodule.span k (Set.range fun g : G ↦ g • v)) f
        (fun g ↦ ?_) (fun f₁ f₂ hf₁ hf₂ ↦ ?_) (fun r f hf ↦ ?_)
      · rw [hsmul g v]; exact Submodule.subset_span ⟨g, rfl⟩
      · rw [add_smul]; exact Submodule.add_mem _ hf₁ hf₂
      · rw [smul_assoc]; exact Submodule.smul_mem _ r hf
  rw [hspan]

end AlgebraBridge

/-! ### 3. Noetherian invariant submodules and subgroup decompositions -/


/-- Over a left Noetherian ring $R$, submonoid restriction preserves monoid-finiteness. -/
lemma IsMonoidFinite.submonoid {R A V : Type*} [Ring R] [IsNoetherianRing R] [Monoid A]
    [AddCommGroup V] [Module R V] [MulAction A V] (S : Submonoid A) {v : V}
    (hv : IsMonoidFinite R A v) : IsMonoidFinite R S v := by
  rw [isMonoidFinite_iff] at hv ⊢; refine hv.of_le (Submodule.span_mono ?_)
  rintro _ ⟨s, rfl⟩; exact ⟨(s : A), rfl⟩

/-- Over a left Noetherian ring $R$, $V^{A\text{-}\mathrm{fin}} \le V^{S\text{-}\mathrm{fin}}$ for
every submonoid $S \le A$. -/
lemma monoidFiniteSubmodule_le_submonoid {R A V : Type*} [Ring R] [IsNoetherianRing R] [Monoid A]
    [AddCommGroup V] [Module R V] [MulAction A V] (S : Submonoid A) :
    monoidFiniteSubmodule R A V ≤ monoidFiniteSubmodule R S V :=
  monoidFiniteSubmodule_le_iff.mpr fun _ hv ↦ (hv.submonoid S).mem_monoidFiniteSubmodule

/-- Over a left Noetherian ring $R$, subgroup restriction preserves monoid-finiteness. -/
lemma IsMonoidFinite.subgroup {R G V : Type*} [Ring R] [IsNoetherianRing R] [Group G]
    [AddCommGroup V] [Module R V] [MulAction G V] (H : Subgroup G) {v : V}
    (hv : IsMonoidFinite R G v) : IsMonoidFinite R H v := hv.submonoid H.toSubmonoid

/-- Over a left Noetherian ring $R$, $V^{G\text{-}\mathrm{fin}} \le V^{H\text{-}\mathrm{fin}}$ for
every subgroup $H \le G$. -/
lemma monoidFiniteSubmodule_le_subgroup {R G V : Type*} [Ring R] [IsNoetherianRing R] [Group G]
    [AddCommGroup V] [Module R V] [MulAction G V] (H : Subgroup G) :
    monoidFiniteSubmodule R G V ≤ monoidFiniteSubmodule R H V :=
  monoidFiniteSubmodule_le_submonoid H.toSubmonoid


section NoetherianInvariant

variable {R A V : Type*} [CommRing R] [IsNoetherianRing R] [Monoid A]
  [AddCommGroup V] [Module R V] [DistribMulAction A V] [SMulCommClass R A V]

/-- Over a Noetherian commutative ring $R$, $v \in V$ is $A$-finite iff $v$ lies in a finitely
generated $A$-invariant $R$-submodule of $V$. -/
theorem isMonoidFinite_iff_exists_fg_invariant {v : V} :
    IsMonoidFinite R A v ↔
      ∃ M : Submodule R V, M.FG ∧ v ∈ M ∧ ∀ a : A, ∀ m ∈ M, a • m ∈ M := by
  constructor
  · intro hv
    have : SMulCommClass A R V := SMulCommClass.symm R A V
    refine ⟨Submodule.span R (Set.range fun a : A ↦ a • v), hv,
      Submodule.subset_span ⟨1, one_smul A v⟩, fun a ↦ ?_⟩
    have hle : Submodule.span R (Set.range fun b : A ↦ b • v) ≤
        (Submodule.span R (Set.range fun b : A ↦ b • v)).comap
          (DistribMulAction.toModuleEnd R V a) := by
      rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩
      exact Submodule.subset_span ⟨a * b, mul_smul a b v⟩
    exact fun _ hm ↦ hle hm
  · rintro ⟨M, hMFG, hvM, hMinv⟩
    rw [isMonoidFinite_iff]; refine hMFG.of_le ?_
    rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact hMinv a v hvM

/-- Over a Noetherian commutative ring $R$, the sum of two $A$-finite vectors is $A$-finite. -/
lemma IsMonoidFinite.add {v w : V} (hv : IsMonoidFinite R A v) (hw : IsMonoidFinite R A w) :
    IsMonoidFinite R A (v + w) := by
  rw [isMonoidFinite_iff_exists_fg_invariant] at hv hw ⊢
  rcases hv with ⟨M₁, hM₁FG, hvM₁, hM₁inv⟩; rcases hw with ⟨M₂, hM₂FG, hwM₂, hM₂inv⟩
  refine ⟨M₁ ⊔ M₂, hM₁FG.sup hM₂FG, Submodule.add_mem_sup hvM₁ hwM₂, fun a m hm ↦ ?_⟩
  rcases Submodule.mem_sup.mp hm with ⟨x, hx, y, hy, rfl⟩
  rw [smul_add]; exact Submodule.add_mem_sup (hM₁inv a x hx) (hM₂inv a y hy)

/-- Over a Noetherian commutative ring $R$, the difference of two $A$-finite vectors is
$A$-finite. -/
lemma IsMonoidFinite.sub {v w : V} (hv : IsMonoidFinite R A v) (hw : IsMonoidFinite R A w) :
    IsMonoidFinite R A (v - w) := by rw [sub_eq_add_neg]; exact hv.add hw.neg

/-- Over a Noetherian commutative ring $R$, any finite sum of $A$-finite vectors is $A$-finite. -/
lemma IsMonoidFinite.sum {ι : Type*} (s : Finset ι) {f : ι → V}
    (hf : ∀ i ∈ s, IsMonoidFinite R A (f i)) : IsMonoidFinite R A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact IsMonoidFinite.zero R A
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Over a Noetherian commutative ring $R$, the action of $A$ preserves $A$-finiteness. -/
lemma IsMonoidFinite.smul_monoid (a : A) {v : V} (hv : IsMonoidFinite R A v) :
    IsMonoidFinite R A (a • v) := by
  rw [isMonoidFinite_iff_exists_fg_invariant] at hv ⊢
  rcases hv with ⟨M, hMFG, hvM, hMinv⟩; exact ⟨M, hMFG, hMinv a v hvM, hMinv⟩

/-- Over a Noetherian commutative ring $R$, $v \in V^{A\text{-}\mathrm{fin}}$ iff $v$ is
$A$-finite. -/
@[simp, grind =] lemma mem_monoidFiniteSubmodule_iff {v : V} :
    v ∈ monoidFiniteSubmodule R A V ↔ IsMonoidFinite R A v := by
  refine ⟨fun hv ↦ ?_, IsMonoidFinite.mem_monoidFiniteSubmodule⟩
  let S : Submodule R V :=
    { carrier := {w : V | IsMonoidFinite R A w}
      zero_mem' := IsMonoidFinite.zero R A
      add_mem' := fun hx hy ↦ hx.add hy
      smul_mem' := fun r _ hx ↦ hx.smul r }
  exact (Submodule.span_le (p := S)).mpr le_rfl hv

/-- Over a Noetherian commutative ring $R$, $V^{A\text{-}\mathrm{fin}}$ is $A$-invariant. -/
lemma smul_mem_monoidFiniteSubmodule (a : A) {v : V} (hv : v ∈ monoidFiniteSubmodule R A V) :
    a • v ∈ monoidFiniteSubmodule R A V := by
  rw [mem_monoidFiniteSubmodule_iff] at hv ⊢; exact hv.smul_monoid a

/-- Over a Noetherian commutative ring $R$, the action of $A$ on $V$ is locally finite iff
$V^{A\text{-}\mathrm{fin}} = \top$. -/
lemma isLocallyFiniteAction_iff_monoidFiniteSubmodule_eq_top :
    IsLocallyFiniteAction R A V ↔ monoidFiniteSubmodule R A V = ⊤ := by
  refine ⟨fun h ↦ @IsLocallyFiniteAction.monoidFiniteSubmodule_eq_top R A V _ _ _ _ h, fun h ↦ ?_⟩
  refine ⟨fun v ↦ ?_⟩; rw [← mem_monoidFiniteSubmodule_iff, h]; exact Submodule.mem_top

end NoetherianInvariant

section SubgroupDecomposition

variable {R G V : Type*} [CommRing R] [IsNoetherianRing R] [Group G]
  [AddCommGroup V] [Module R V] [DistribMulAction G V] [SMulCommClass R G V]

/-- Over a Noetherian commutative ring $R$, if $H_2$ has finite orbits on $V$, $H_3$ acts trivially
on $V$, and $G = S H_2 H_1 H_3$ for a finite set $S \subseteq G$, then $G$-finiteness coincides
with $H_1$-finiteness. -/
theorem isMonoidFinite_iff_of_finset_mul_subgroup (H₁ H₂ H₃ : Subgroup G)
    (hH₂ : ∀ w : V, (Set.range fun h : H₂ ↦ (h : G) • w).Finite)
    (hH₃ : ∀ h ∈ H₃, ∀ w : V, h • w = w) (S : Finset G)
    (hS : ∀ g : G, ∃ s ∈ S, ∃ h₂ ∈ H₂, ∃ h₁ ∈ H₁, ∃ h₃ ∈ H₃, g = s * h₂ * h₁ * h₃) {v : V} :
    IsMonoidFinite R G v ↔ IsMonoidFinite R H₁ v := by
  refine ⟨fun hv ↦ hv.subgroup H₁, fun hv ↦ ?_⟩
  have : SMulCommClass G R V := SMulCommClass.symm R G V
  rcases hv with ⟨F, hF⟩
  let U : Set V :=
    ⋃ s ∈ (S : Set G), ⋃ w ∈ (F : Set V), Set.range fun h : H₂ ↦ (s * (h : G)) • w
  have hU_fin : U.Finite := by
    refine S.finite_toSet.biUnion fun s _ ↦ F.finite_toSet.biUnion fun w _ ↦ ?_
    have hmap : (Set.range fun h : H₂ ↦ (s * (h : G)) • w) =
        (fun x : V ↦ s • x) '' Set.range fun h : H₂ ↦ (h : G) • w := by
      ext y; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, mul_smul]
    rw [hmap]; exact (hH₂ w).image _
  rw [isMonoidFinite_iff]; refine (Submodule.fg_span hU_fin).of_le ?_
  rw [Submodule.span_le]; rintro _ ⟨g, rfl⟩; dsimp only [SetLike.mem_coe]
  obtain ⟨s, hs, h₂, hh₂, h₁, hh₁, h₃, hh₃, rfl⟩ := hS g
  have hact : (s * h₂ * h₁ * h₃) • v = (s * h₂) • (h₁ • v) := by
    rw [mul_smul, mul_smul (s * h₂) h₁ (h₃ • v), hH₃ h₃ hh₃ v]
  rw [hact]
  have hh₁v : h₁ • v ∈ Submodule.span R (F : Set V) := by
    rw [hF]; exact Submodule.subset_span ⟨⟨h₁, hh₁⟩, rfl⟩
  have hle : Submodule.span R (F : Set V) ≤
      (Submodule.span R U).comap (DistribMulAction.toModuleEnd R V (s * h₂)) := by
    rw [Submodule.span_le]; intro w hw; apply Submodule.subset_span
    simp only [U, Set.mem_iUnion, Set.mem_range]; exact ⟨s, hs, w, hw, ⟨h₂, hh₂⟩, rfl⟩
  exact hle hh₁v

/-- Under $G = S H_2 H_1 H_3$ over a Noetherian commutative ring $R$,
$V^{G\text{-}\mathrm{fin}} = V^{H_1\text{-}\mathrm{fin}}$. -/
theorem monoidFiniteSubmodule_eq_of_finset_mul_subgroup (H₁ H₂ H₃ : Subgroup G)
    (hH₂ : ∀ w : V, (Set.range fun h : H₂ ↦ (h : G) • w).Finite)
    (hH₃ : ∀ h ∈ H₃, ∀ w : V, h • w = w) (S : Finset G)
    (hS : ∀ g : G, ∃ s ∈ S, ∃ h₂ ∈ H₂, ∃ h₁ ∈ H₁, ∃ h₃ ∈ H₃, g = s * h₂ * h₁ * h₃) :
    monoidFiniteSubmodule R G V = monoidFiniteSubmodule R H₁ V := by
  ext v; rw [mem_monoidFiniteSubmodule_iff, mem_monoidFiniteSubmodule_iff]
  exact isMonoidFinite_iff_of_finset_mul_subgroup H₁ H₂ H₃ hH₂ hH₃ S hS

end SubgroupDecomposition

section CommGroupFiniteIndex

variable {R G V : Type*} [CommRing R] [IsNoetherianRing R] [CommGroup G]
  [AddCommGroup V] [Module R V] [DistribMulAction G V] [SMulCommClass R G V]

/-- For a commutative group $G$ over a Noetherian commutative ring $R$, if $H_2$ has finite orbits
on $V$, $H_3$ acts trivially on $V$, and $H_1 \sqcup H_2 \sqcup H_3$ has finite index in $G$, then
$G$-finiteness coincides with $H_1$-finiteness. -/
theorem isMonoidFinite_iff_of_finiteIndex_sup (H₁ H₂ H₃ : Subgroup G) [(H₁ ⊔ H₂ ⊔ H₃).FiniteIndex]
    (hH₂ : ∀ w : V, (Set.range fun h : H₂ ↦ (h : G) • w).Finite)
    (hH₃ : ∀ h ∈ H₃, ∀ w : V, h • w = w) {v : V} :
    IsMonoidFinite R G v ↔ IsMonoidFinite R H₁ v := by
  classical
  let K : Subgroup G := H₁ ⊔ H₂ ⊔ H₃
  have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  cases nonempty_fintype (G ⧸ K)
  let σ : G ⧸ K → G := Function.surjInv QuotientGroup.mk_surjective
  refine isMonoidFinite_iff_of_finset_mul_subgroup H₁ H₂ H₃ hH₂ hH₃ (Finset.univ.image σ) fun g ↦ ?_
  let q : G ⧸ K := QuotientGroup.mk g
  have hmem : (σ q)⁻¹ * g ∈ K :=
    QuotientGroup.eq.mp (Function.surjInv_eq QuotientGroup.mk_surjective q)
  obtain ⟨u, hu, h₃, hh₃, huh₃⟩ := Subgroup.mem_sup.mp hmem
  obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := Subgroup.mem_sup.mp hu
  refine ⟨σ q, Finset.mem_image_of_mem σ (Finset.mem_univ q), h₂, hh₂, h₁, hh₁, h₃, hh₃, ?_⟩
  calc
    g = σ q * ((σ q)⁻¹ * g) := (mul_inv_cancel_left (σ q) g).symm
    _ = σ q * (h₁ * h₂ * h₃) := by rw [← huh₃]
    _ = σ q * (h₂ * h₁ * h₃) := by rw [mul_comm h₁ h₂]
    _ = σ q * h₂ * h₁ * h₃ := by simp only [mul_assoc]

/-- For a commutative group $G$ over a Noetherian commutative ring $R$, if $H_2$ has finite orbits
on $V$, $H_3$ acts trivially on $V$, and $H_1 \sqcup H_2 \sqcup H_3$ has finite index in $G$, then
$V^{G\text{-}\mathrm{fin}} = V^{H_1\text{-}\mathrm{fin}}$. -/
theorem monoidFiniteSubmodule_eq_of_finiteIndex_sup (H₁ H₂ H₃ : Subgroup G)
    [(H₁ ⊔ H₂ ⊔ H₃).FiniteIndex] (hH₂ : ∀ w : V, (Set.range fun h : H₂ ↦ (h : G) • w).Finite)
    (hH₃ : ∀ h ∈ H₃, ∀ w : V, h • w = w) :
    monoidFiniteSubmodule R G V = monoidFiniteSubmodule R H₁ V := by
  ext v; rw [mem_monoidFiniteSubmodule_iff, mem_monoidFiniteSubmodule_iff]
  exact isMonoidFinite_iff_of_finiteIndex_sup H₁ H₂ H₃ hH₂ hH₃

end CommGroupFiniteIndex

end Module

/-! ### 4. Endomorphism-finite vectors and submodules -/

namespace LinearMap

section Semiring

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- An element $v \in V$ is *$t$-finite* (`PaperLib.LinearMap.IsEndoFinite t v`) if the
trajectory submodule $\mathrm{span}_R\{t^n(v) \mid n \in \mathbb{N}\} \le V$ is finitely generated
over $R$. -/
@[expose] def IsEndoFinite (t : V →ₗ[R] V) (v : V) : Prop :=
  (Submodule.span R (Set.range fun n : ℕ ↦ (t ^ n) v)).FG

/-- Explicit definitional unfolding of `PaperLib.LinearMap.IsEndoFinite`. -/
lemma isEndoFinite_def (t : V →ₗ[R] V) (v : V) :
    IsEndoFinite t v = (Submodule.span R (Set.range fun n : ℕ ↦ (t ^ n) v)).FG := rfl

/-- An element $v \in V$ is $t$-finite if and only if
$\mathrm{span}_R\{t^n(v) \mid n \in \mathbb{N}\}$ is finitely generated over $R$. -/
@[grind =] lemma isEndoFinite_iff {t : V →ₗ[R] V} {v : V} :
    IsEndoFinite t v ↔ (Submodule.span R (Set.range fun n : ℕ ↦ (t ^ n) v)).FG := Iff.rfl

/-- An element $v \in V$ is $t$-finite iff it is monoid-finite under `Submonoid.powers t`. -/
lemma isEndoFinite_iff_isMonoidFinite_powers {t : V →ₗ[R] V} {v : V} :
    IsEndoFinite t v ↔ Module.IsMonoidFinite R (Submonoid.powers t) v := by
  rw [isEndoFinite_iff, Module.isMonoidFinite_iff]
  have hrange : (Set.range fun n : ℕ ↦ (t ^ n) v) =
      Set.range fun a : Submonoid.powers t ↦ a • v := by
    ext x; simp only [Set.mem_range, Subtype.exists, Submonoid.mem_powers_iff]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨t ^ n, ⟨n, rfl⟩, hn⟩, fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ⟨n, hn⟩⟩
  rw [hrange]

/-- Zero is $t$-finite for every $R$-linear endomorphism $t : V \to_R V$. -/
lemma IsEndoFinite.zero (t : V →ₗ[R] V) : IsEndoFinite t (0 : V) :=
  isEndoFinite_iff_isMonoidFinite_powers.mpr (Module.IsMonoidFinite.zero R (Submonoid.powers t))

/-- Intertwining linear maps $f \circ t = s \circ f$ send $t$-finite vectors to $s$-finite
vectors. -/
lemma IsEndoFinite.map {W : Type*} [AddCommMonoid W] [Module R W] {t : V →ₗ[R] V} {s : W →ₗ[R] W}
    {v : V} (hv : IsEndoFinite t v) (f : V →ₗ[R] W) (hf : ∀ x : V, f (t x) = s (f x)) :
    IsEndoFinite s (f v) := by
  rw [isEndoFinite_iff] at hv ⊢
  have hpow : ∀ n : ℕ, f ((t ^ n) v) = (s ^ n) (f v) := fun n ↦ by
    simpa only [FunLike.coe_pow_eq_iterate] using Function.Semiconj.iterate_right hf n v
  have hmap : Submodule.span R (Set.range fun n : ℕ ↦ (s ^ n) (f v)) =
      (Submodule.span R (Set.range fun n : ℕ ↦ (t ^ n) v)).map f := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span R ∘ Set.range) (funext fun n ↦ (hpow n).symm)
  rw [hmap]; exact hv.map f

/-- Iterates $t^k$ preserve $t$-finiteness. -/
lemma IsEndoFinite.pow_apply {t : V →ₗ[R] V} (k : ℕ) {v : V} (hv : IsEndoFinite t v) :
    IsEndoFinite t ((t ^ k) v) :=
  hv.map (t ^ k) fun x ↦ by
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]

/-- Applying $t$ preserves $t$-finiteness. -/
lemma IsEndoFinite.apply {t : V →ₗ[R] V} {v : V} (hv : IsEndoFinite t v) :
    IsEndoFinite t (t v) := by simpa only [pow_one] using hv.pow_apply 1

/-- The *$t$-finite submodule* $V^{t\text{-}\mathrm{fin}} \le V$ generated over $R$ by the
$t$-finite elements of $V$. -/
@[expose] def endoFiniteSubmodule (t : V →ₗ[R] V) : Submodule R V :=
  Submodule.span R {v : V | IsEndoFinite t v}

/-- Explicit definitional unfolding of `PaperLib.LinearMap.endoFiniteSubmodule`. -/
lemma endoFiniteSubmodule_def (t : V →ₗ[R] V) :
    endoFiniteSubmodule t = Submodule.span R {v : V | IsEndoFinite t v} := rfl

/-- $V^{t\text{-}\mathrm{fin}}$ coincides with `PaperLib.Module.monoidFiniteSubmodule` for
`Submonoid.powers t`. -/
lemma endoFiniteSubmodule_eq_monoidFiniteSubmodule_powers (t : V →ₗ[R] V) :
    endoFiniteSubmodule t = Module.monoidFiniteSubmodule R (Submonoid.powers t) V := by
  rw [endoFiniteSubmodule_def, Module.monoidFiniteSubmodule_def]
  congr 1; ext v; exact isEndoFinite_iff_isMonoidFinite_powers

/-- Every $t$-finite element $v \in V$ belongs to `endoFiniteSubmodule t`. -/
lemma IsEndoFinite.mem_endoFiniteSubmodule {t : V →ₗ[R] V} {v : V} (hv : IsEndoFinite t v) :
    v ∈ endoFiniteSubmodule t := Submodule.subset_span hv

/-- The $t$-finite submodule `endoFiniteSubmodule t` is contained in $M$ if and only if every
$t$-finite vector of $V$ lies in $M$. -/
@[grind =] lemma endoFiniteSubmodule_le_iff {t : V →ₗ[R] V} {M : Submodule R V} :
    endoFiniteSubmodule t ≤ M ↔ ∀ v : V, IsEndoFinite t v → v ∈ M := Submodule.span_le

/-- Over a Noetherian $R$-module $V$, every vector $v \in V$ is $t$-finite. -/
theorem isEndoFinite_of_isNoetherian [IsNoetherian R V] (t : V →ₗ[R] V) (v : V) :
    IsEndoFinite t v := IsNoetherian.noetherian _

/-- Over a Noetherian $R$-module $V$, $V^{t\text{-}\mathrm{fin}} = \top$. -/
theorem endoFiniteSubmodule_eq_top_of_isNoetherian [IsNoetherian R V] (t : V →ₗ[R] V) :
    endoFiniteSubmodule t = ⊤ :=
  Submodule.eq_top_iff'.mpr fun v ↦ (isEndoFinite_of_isNoetherian t v).mem_endoFiniteSubmodule

private lemma span_range_pow_eq_span_image_range_of_pow_eq_sum {t : V →ₗ[R] V} {v : V} {n : ℕ}
    {a : ℕ → R} (hrel : (t ^ n) v = ∑ i ∈ Finset.range n, a i • (t ^ i) v) :
    Submodule.span R (Set.range fun k : ℕ ↦ (t ^ k) v) =
      Submodule.span R ((fun k : ℕ ↦ (t ^ k) v) '' (Finset.range n : Set ℕ)) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; dsimp only [SetLike.mem_coe]
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < n
      · exact Submodule.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩
      · have hnk : n ≤ k := le_of_not_gt hk
        have hsplit : (t ^ k) v = (t ^ (k - n)) ((t ^ n) v) := by
          rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hnk]
        rw [hsplit, hrel, map_sum]; refine Submodule.sum_mem _ fun i hi ↦ ?_
        rw [map_smul]; refine Submodule.smul_mem _ (a i) ?_
        have hmul : (t ^ (k - n)) ((t ^ i) v) = (t ^ (k - n + i)) v := by
          rw [← mul_apply_eq_comp, ← pow_add]
        rw [hmul]; have hi_lt : i < n := Finset.mem_range.mp hi
        exact ih (k - n + i) (by omega)
  · exact Submodule.span_mono fun _ ⟨k, _, hk⟩ ↦ ⟨k, hk⟩

/-- An element $v \in V$ is $t$-finite iff $\mathrm{span}_R\{t^k(v) \mid k \in \mathbb{N}\} =
\mathrm{span}_R\{t^i(v) \mid i < n\}$ for some $n \in \mathbb{N}$. -/
theorem isEndoFinite_iff_exists_finset_range_span {t : V →ₗ[R] V} {v : V} :
    IsEndoFinite t v ↔
      ∃ n : ℕ, Submodule.span R (Set.range fun k : ℕ ↦ (t ^ k) v) =
        Submodule.span R ((fun k : ℕ ↦ (t ^ k) v) '' (Finset.range n : Set ℕ)) := by
  constructor
  · intro hv
    rw [isEndoFinite_iff, Submodule.fg_span_iff_fg_span_finset_subset] at hv
    rcases hv with ⟨s, hs_sub, hs_eq⟩
    choose idx hidx using fun x : s ↦ hs_sub x.property
    classical
    refine ⟨s.attach.sup idx + 1,
      le_antisymm ?_ (Submodule.span_mono fun _ ⟨k, _, hk⟩ ↦ ⟨k, hk⟩)⟩
    rw [hs_eq]; refine Submodule.span_mono fun x hx ↦ ⟨idx ⟨x, hx⟩, ?_, hidx ⟨x, hx⟩⟩
    rw [Finset.mem_coe, Finset.mem_range]
    have hle : idx ⟨x, hx⟩ ≤ s.attach.sup idx :=
      Finset.le_sup (f := idx) (Finset.mem_attach s ⟨x, hx⟩)
    omega
  · rintro ⟨n, hn⟩; rw [isEndoFinite_iff, hn]
    exact Submodule.fg_span ((Finset.finite_toSet (Finset.range n)).image _)

/-- An element $v \in V$ is $t$-finite iff $t^n(v) = \sum_{i < n} a_i \cdot t^i(v)$ for some
$n \in \mathbb{N}$ and $a_0, \dots, a_{n-1} \in R$. -/
theorem isEndoFinite_iff_exists_pow_eq_sum {t : V →ₗ[R] V} {v : V} :
    IsEndoFinite t v ↔
      ∃ (n : ℕ) (a : ℕ → R), (t ^ n) v = ∑ i ∈ Finset.range n, a i • (t ^ i) v := by
  rw [isEndoFinite_iff_exists_finset_range_span]
  refine ⟨?_, fun ⟨n, _, hrel⟩ ↦ ⟨n, span_range_pow_eq_span_image_range_of_pow_eq_sum hrel⟩⟩
  rintro ⟨n, hn⟩
  have hmem : (t ^ n) v ∈
      Submodule.span R ((fun k : ℕ ↦ (t ^ k) v) '' (Finset.range n : Set ℕ)) := by
    rw [← hn]; exact Submodule.subset_span ⟨n, rfl⟩
  have hlin : ∀ (m : ℕ) {w : V},
      w ∈ Submodule.span R ((fun k : ℕ ↦ (t ^ k) v) '' (Finset.range m : Set ℕ)) →
        ∃ a : ℕ → R, w = ∑ i ∈ Finset.range m, a i • (t ^ i) v := by
    intro m; induction m with
    | zero =>
      intro w hw
      simp only [Finset.range_zero, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
        Submodule.mem_bot, Finset.sum_empty] at hw ⊢
      exact ⟨fun _ ↦ 0, hw⟩
    | succ m ih =>
      intro w hw
      rw [Finset.range_add_one, Finset.coe_insert, Set.image_insert_eq,
        Submodule.mem_span_insert] at hw
      rcases hw with ⟨r, z, hz, rfl⟩; obtain ⟨a, rfl⟩ := ih hz
      refine ⟨fun i ↦ if i = m then r else a i, ?_⟩
      rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
      simp only [↓reduceIte]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ m := ne_of_lt (Finset.mem_range.mp hi)
      simp only [hne, ↓reduceIte]
  obtain ⟨a, ha⟩ := hlin n hmem; exact ⟨n, a, ha⟩

/-- An element $v \in V$ is $t$-finite iff $t^n(v) = \sum_{i < n} a_i \cdot t^i(v)$ for some
$n > 0$ and $a_0, \dots, a_{n-1} \in R$. -/
theorem isEndoFinite_iff_exists_pos_pow_eq_sum {t : V →ₗ[R] V} {v : V} :
    IsEndoFinite t v ↔
      ∃ n > 0, ∃ a : ℕ → R, (t ^ n) v = ∑ i ∈ Finset.range n, a i • (t ^ i) v := by
  rw [isEndoFinite_iff_exists_pow_eq_sum]
  refine ⟨?_, fun ⟨n, _, a, hrel⟩ ↦ ⟨n, a, hrel⟩⟩
  rintro ⟨n, a, hrel⟩; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, one_apply_eq_self, Finset.range_zero, Finset.sum_empty] at hrel
    refine ⟨1, Nat.one_pos, fun _ ↦ 0, ?_⟩
    simp only [pow_one, hrel, map_zero, Finset.range_one, Finset.sum_singleton, zero_smul]
  · exact ⟨n, hn, a, hrel⟩

/-- Any element $v \in V$ satisfying $t(t(v)) = v$ is $t$-finite. -/
theorem isEndoFinite_of_apply_apply_eq {t : V →ₗ[R] V} {v : V} (ht : t (t v) = v) :
    IsEndoFinite t v := by
  rw [isEndoFinite_iff_exists_pow_eq_sum]
  refine ⟨2, fun i ↦ if i = 0 then 1 else 0, ?_⟩
  simp only [sq, mul_apply_eq_comp, ht, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    ↓reduceIte, pow_zero, one_apply_eq_self, one_smul, zero_add, Nat.one_ne_zero, zero_smul,
    add_zero]

end Semiring


/-- Over a commutative semiring $R$, $R$-scalar multiplication preserves $t$-finiteness. -/
lemma IsEndoFinite.smul {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    {t : V →ₗ[R] V} (r : R) {v : V} (hv : IsEndoFinite t v) : IsEndoFinite t (r • v) :=
  hv.map (LinearMap.lsmul R V r) fun x ↦ (map_smul t r x).symm

/-- Over a ring $R$, negation preserves $t$-finiteness. -/
lemma IsEndoFinite.neg {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {t : V →ₗ[R] V}
    {v : V} (hv : IsEndoFinite t v) : IsEndoFinite t (-v) :=
  hv.map (-LinearMap.id) fun x ↦ (map_neg t x).symm


section NoetherianRing

variable {R V : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup V] [Module R V]

/-- Over a Noetherian commutative ring $R$, $v \in V$ is $t$-finite iff $v$ lies in a finitely
generated $t$-invariant $R$-submodule of $V$. -/
theorem isEndoFinite_iff_exists_fg_invariant {t : V →ₗ[R] V} {v : V} :
    IsEndoFinite t v ↔ ∃ M : Submodule R V, M.FG ∧ v ∈ M ∧ ∀ m ∈ M, t m ∈ M := by
  constructor
  · intro hv
    refine ⟨Submodule.span R (Set.range fun n : ℕ ↦ (t ^ n) v), hv,
      Submodule.subset_span ⟨0, rfl⟩, ?_⟩
    have hle : Submodule.span R (Set.range fun n : ℕ ↦ (t ^ n) v) ≤
        (Submodule.span R (Set.range fun n : ℕ ↦ (t ^ n) v)).comap t := by
      rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
      refine Submodule.subset_span ⟨n + 1, ?_⟩; dsimp only; rw [pow_succ', mul_apply_eq_comp]
    exact fun _ hm ↦ hle hm
  · rintro ⟨M, hMFG, hvM, hMinv⟩
    rw [isEndoFinite_iff]; refine hMFG.of_le ?_
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; dsimp only [SetLike.mem_coe]
    induction n with
    | zero => rw [pow_zero, one_apply_eq_self]; exact hvM
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hMinv _ ih

/-- Over a Noetherian commutative ring $R$, the sum of two $t$-finite vectors is $t$-finite. -/
lemma IsEndoFinite.add {t : V →ₗ[R] V} {v w : V} (hv : IsEndoFinite t v) (hw : IsEndoFinite t w) :
    IsEndoFinite t (v + w) := by
  rw [isEndoFinite_iff_isMonoidFinite_powers] at hv hw ⊢; exact hv.add hw

/-- Over a Noetherian commutative ring $R$, the difference of two $t$-finite vectors is
$t$-finite. -/
lemma IsEndoFinite.sub {t : V →ₗ[R] V} {v w : V} (hv : IsEndoFinite t v) (hw : IsEndoFinite t w) :
    IsEndoFinite t (v - w) := by
  rw [isEndoFinite_iff_isMonoidFinite_powers] at hv hw ⊢; exact hv.sub hw

/-- Over a Noetherian commutative ring $R$, any finite sum of $t$-finite vectors is $t$-finite. -/
lemma IsEndoFinite.sum {t : V →ₗ[R] V} {ι : Type*} (s : Finset ι) {f : ι → V}
    (hf : ∀ i ∈ s, IsEndoFinite t (f i)) : IsEndoFinite t (∑ i ∈ s, f i) := by
  rw [isEndoFinite_iff_isMonoidFinite_powers]
  exact Module.IsMonoidFinite.sum s fun i hi ↦
    isEndoFinite_iff_isMonoidFinite_powers.mp (hf i hi)

/-- Over a Noetherian commutative ring $R$, $v \in V^{t\text{-}\mathrm{fin}}$ iff $v$ is
$t$-finite. -/
@[simp, grind =] lemma mem_endoFiniteSubmodule_iff {t : V →ₗ[R] V} {v : V} :
    v ∈ endoFiniteSubmodule t ↔ IsEndoFinite t v := by
  rw [endoFiniteSubmodule_eq_monoidFiniteSubmodule_powers, Module.mem_monoidFiniteSubmodule_iff,
    isEndoFinite_iff_isMonoidFinite_powers]

/-- Over a Noetherian commutative ring $R$, $V^{t\text{-}\mathrm{fin}}$ is $t$-invariant. -/
theorem apply_mem_endoFiniteSubmodule {t : V →ₗ[R] V} {v : V} (hv : v ∈ endoFiniteSubmodule t) :
    t v ∈ endoFiniteSubmodule t := by
  rw [mem_endoFiniteSubmodule_iff] at hv ⊢; exact hv.apply

end NoetherianRing

end LinearMap

/-! ### 5. Positive and negative action-finiteness and trajectory-finiteness witnesses -/

namespace Module

private lemma isMonoidFinite_powers_of_involutive {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] {t : V →ₗ[R] V} (ht : ∀ x : V, t (t x) = x) (v : V) :
    IsMonoidFinite R (Submonoid.powers t) v :=
  LinearMap.isEndoFinite_iff_isMonoidFinite_powers.mp
    (LinearMap.isEndoFinite_of_apply_apply_eq (ht v))

/-- Positive witness on $\mathbb{Z} \times \mathbb{Z}$: $(1, 0)$ is a nonzero monoid-finite vector
moved by coordinate swap. -/
theorem exists_isMonoidFinite_int_prod :
    ∃ (t : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) (v : ℤ × ℤ),
      v ≠ 0 ∧ t v ≠ v ∧ IsMonoidFinite ℤ (Submonoid.powers t) v := by
  let t : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap
  exact ⟨t, (1, 0), by decide, by decide, isMonoidFinite_powers_of_involutive (fun _ ↦ rfl) _⟩

/-- Positive witness on $\mathbb{Z} \times \mathbb{Z}$: the power submonoid of coordinate swap acts
nontrivially and locally finitely over $\mathbb{Z}$. -/
theorem exists_isLocallyFiniteAction_int_prod :
    ∃ t : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ),
      t ≠ 0 ∧ t ≠ LinearMap.id ∧ IsLocallyFiniteAction ℤ (Submonoid.powers t) (ℤ × ℤ) := by
  let t : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap
  refine ⟨t, fun h ↦ by simpa [t] using LinearMap.congr_fun h (1, 0),
    fun h ↦ by simpa [t] using LinearMap.congr_fun h (1, 0),
    ⟨isMonoidFinite_powers_of_involutive (fun _ ↦ rfl)⟩⟩

private noncomputable def finsuppSuccEndo : (ℕ →₀ ℤ) →ₗ[ℤ] (ℕ →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ Nat.succ

private lemma finsuppSuccEndo_pow_single_zero (n : ℕ) :
    (finsuppSuccEndo ^ n) (Finsupp.single 0 (1 : ℤ)) = Finsupp.single n 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, finsuppSuccEndo, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]

private lemma not_isMonoidFinite_finsuppSuccEndo_single_zero :
    ¬ IsMonoidFinite ℤ (Submonoid.powers finsuppSuccEndo) (Finsupp.single 0 (1 : ℤ)) := by
  rw [isMonoidFinite_iff]; rintro ⟨s, hs⟩
  let N : ℕ := s.sup (fun f ↦ f.support.sup id) + 1
  have hle : Submodule.span ℤ (s : Set (ℕ →₀ ℤ)) ≤
      LinearMap.ker (FunLike.evalLinearMap ℤ (ℕ →₀ ℤ) N) := by
    rw [Submodule.span_le]; intro f hf
    rw [SetLike.mem_coe, LinearMap.mem_ker, FunLike.evalLinearMap_apply]; by_contra hne
    have hsup : N ≤ f.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
    have hfs : f.support.sup id ≤ s.sup (fun g ↦ g.support.sup id) :=
      Finset.le_sup (f := fun g : ℕ →₀ ℤ ↦ g.support.sup id) hf
    omega
  have hmem : Finsupp.single N (1 : ℤ) ∈
      Submodule.span ℤ (Set.range fun a : Submonoid.powers finsuppSuccEndo ↦
        a • Finsupp.single 0 (1 : ℤ)) :=
    Submodule.subset_span
      ⟨⟨finsuppSuccEndo ^ N, (Submonoid.mem_powers_iff _ _).mpr ⟨N, rfl⟩⟩,
        finsuppSuccEndo_pow_single_zero N⟩
  rw [← hs] at hmem
  have hzero : FunLike.evalLinearMap ℤ (ℕ →₀ ℤ) N (Finsupp.single N 1) = 0 := hle hmem
  simp at hzero

/-- Negative witness on $\mathbb{Z}^{(\mathbb{N})}$: $e_0$ is not monoid-finite under the forward
shift endomorphism. -/
theorem exists_not_isMonoidFinite_finsupp_int :
    ∃ (t : (ℕ →₀ ℤ) →ₗ[ℤ] (ℕ →₀ ℤ)) (v : ℕ →₀ ℤ),
      ¬ IsMonoidFinite ℤ (Submonoid.powers t) v :=
  ⟨finsuppSuccEndo, Finsupp.single 0 1, not_isMonoidFinite_finsuppSuccEndo_single_zero⟩

/-- Negative witness on $\mathbb{Z}^{(\mathbb{N})}$: the forward shift power submonoid does not act
locally finitely over $\mathbb{Z}$. -/
theorem exists_not_isLocallyFiniteAction_finsupp_int :
    ∃ t : (ℕ →₀ ℤ) →ₗ[ℤ] (ℕ →₀ ℤ),
      ¬ IsLocallyFiniteAction ℤ (Submonoid.powers t) (ℕ →₀ ℤ) :=
  ⟨finsuppSuccEndo, fun h ↦
    not_isMonoidFinite_finsuppSuccEndo_single_zero (h.isMonoidFinite (Finsupp.single 0 1))⟩

end Module

namespace LaurentPolynomial

section ShiftEndo

variable {R : Type*} [CommSemiring R]

/-- Multiplication by $T^1$ as an $R$-linear shift endomorphism on `LaurentPolynomial R`. -/
@[expose] noncomputable def shiftEndo : LaurentPolynomial R →ₗ[R] LaurentPolynomial R :=
  LinearMap.mulLeft R (LaurentPolynomial.T 1)

/-- Explicit definitional unfolding of `PaperLib.LaurentPolynomial.shiftEndo`. -/
lemma shiftEndo_def :
    (shiftEndo : LaurentPolynomial R →ₗ[R] LaurentPolynomial R) =
      LinearMap.mulLeft R (LaurentPolynomial.T 1) := rfl

/-- Applying `PaperLib.LaurentPolynomial.shiftEndo` multiplies by `T 1` on the left. -/
@[simp, grind =] lemma shiftEndo_apply (f : LaurentPolynomial R) :
    shiftEndo f = LaurentPolynomial.T 1 * f := rfl

/-- Iterates of `PaperLib.LaurentPolynomial.shiftEndo` translate monomials
$T^z \mapsto T^{z+k}$. -/
lemma shiftEndo_pow_T (k : ℕ) (z : ℤ) :
    (shiftEndo ^ k) (LaurentPolynomial.T z : LaurentPolynomial R) =
      LaurentPolynomial.T (z + (k : ℤ)) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih z, shiftEndo_apply, ← LaurentPolynomial.T_add]
    congr 1; omega

/-- Over any nontrivial commutative semiring $R$, $T^0 \in R[T, T^{-1}]$ is not endomorphism-finite
under `PaperLib.LaurentPolynomial.shiftEndo`. -/
theorem not_isEndoFinite_shiftEndo_T_zero [Nontrivial R] :
    ¬ LinearMap.IsEndoFinite (shiftEndo : LaurentPolynomial R →ₗ[R] LaurentPolynomial R)
        (LaurentPolynomial.T 0) := by
  rw [LinearMap.isEndoFinite_iff_exists_pow_eq_sum]; rintro ⟨n, a, hrel⟩
  have hcoeff := congrArg
    (fun f : LaurentPolynomial R ↦ FunLike.evalLinearMap R (ℤ →₀ R) (n : ℤ) f.coeff) hrel
  simp only [shiftEndo_pow_T, zero_add, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul,
    map_sum, map_smul, FunLike.evalLinearMap_apply, LaurentPolynomial.T_apply, ↓reduceIte,
    smul_eq_mul] at hcoeff
  have hrhs : (∑ i ∈ Finset.range n, a i * (if (n : ℤ) = (i : ℤ) then (1 : R) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : (n : ℤ) ≠ (i : ℤ) := by have := Finset.mem_range.mp hi; omega
    simp only [hne, ↓reduceIte, mul_zero]
  rw [hrhs] at hcoeff; exact one_ne_zero hcoeff

end ShiftEndo

end LaurentPolynomial

namespace LinearMap

/-- Positive witness for `PaperLib.LinearMap.IsEndoFinite` on $\mathbb{Z} \times \mathbb{Z}$
under coordinate swap. -/
theorem exists_isEndoFinite_int_prod :
    ∃ (t : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) (v : ℤ × ℤ),
      v ≠ 0 ∧ t v ≠ 0 ∧ t v ≠ v ∧ IsEndoFinite t v := by
  let t : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap
  exact ⟨t, (1, 0), by decide, by decide, by decide, isEndoFinite_of_apply_apply_eq rfl⟩

/-- Negative witness for `PaperLib.LinearMap.IsEndoFinite` on $\mathbb{Z}[T, T^{-1}]$ under
multiplication by $T$. -/
theorem exists_not_isEndoFinite_laurentPolynomial_int :
    ∃ (t : LaurentPolynomial ℤ →ₗ[ℤ] LaurentPolynomial ℤ) (v : LaurentPolynomial ℤ),
      ¬ IsEndoFinite t v :=
  ⟨LaurentPolynomial.shiftEndo, LaurentPolynomial.T 0,
    LaurentPolynomial.not_isEndoFinite_shiftEndo_T_zero⟩

end LinearMap

end PaperLib
