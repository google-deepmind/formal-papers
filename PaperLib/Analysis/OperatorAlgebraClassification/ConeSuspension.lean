module

public import PaperLib.Analysis.OperatorAlgebraClassification.IndexExact
public import PaperLib.Analysis.OperatorAlgebraClassification.KTheorySuspension
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# Cone, Suspension, Loop $C^*$-Algebras, and the Suspension Isomorphism

Builds the nonunital $C^*$-algebras $CA$ (`Cone A`), $SA$ (`Suspension A`), and
$LA = \{f \in C([0, 1], A) \mid f(0) = f(1)\}$ (`LoopCStar A`), factoring the cone and suspension
constructions and exactness theorems onto the canonical carriers `ConeCStar` and `SuspCStar` from
`PaperLib.Analysis.OperatorAlgebraClassification.KTheorySuspension`. Provides the spectral-order
wrappers, the natural suspension isomorphism `coneIndexEquiv : NK1 A ≃+ NK0 (Suspension A)`, and
the split loop sequence $0 \to SA \to LA \xrightarrow{\mathrm{ev}_0} A \to 0$ with its induced
$K$-theory direct sums.

## Main declarations

- `CStarAlgebra.coneSubalg`, `CStarAlgebra.suspSubalg`, `CStarAlgebra.loopSubalgebra`,
  `CStarAlgebra.Cone`, `CStarAlgebra.Suspension`, `CStarAlgebra.LoopCStar`: closed
  $*$-subalgebras of $C([0, 1], A)$ (factoring cone and suspension onto `coneSubalgebra` /
  `ConeCStar` and `suspSubalgebra` / `SuspCStar`) and their nonunital $C^*$-algebra carriers.
- `CStarAlgebra.Cone.evalOne`, `CStarAlgebra.Cone.evalOne_surjective`,
  `CStarAlgebra.Cone.nontrivial`, `CStarAlgebra.Cone.contractHomotopy`,
  `CStarAlgebra.Cone.subsingleton_nk0`, `CStarAlgebra.Cone.subsingleton_nk1`: evaluation at $1$,
  non-vacuity, contraction homotopy, and $K$-theoretic contractibility of $CA$.
- `CStarAlgebra.Suspension.toCone`, `CStarAlgebra.Suspension.cone_exact`,
  `CStarAlgebra.Suspension.map`, `CStarAlgebra.Suspension.map_injective`,
  `CStarAlgebra.Suspension.map_surjective`, `CStarAlgebra.Suspension.map_exact`: cone exact
  sequence $0 \to SA \to CA \xrightarrow{\mathrm{ev}_1} A \to 0$ and exactness of $S$.
- `CStarAlgebra.coneIndexEquiv`, `CStarAlgebra.coneIndexEquiv_natural`: natural suspension
  isomorphism $NK_1(A) \simeq_+ NK_0(SA)$.
- `CStarAlgebra.LoopCStar.ofSuspension`, `CStarAlgebra.LoopCStar.evalZero`,
  `CStarAlgebra.LoopCStar.const`, `CStarAlgebra.LoopCStar.nontrivial`,
  `CStarAlgebra.LoopCStar.loop_exact`, `CStarAlgebra.LoopCStar.nk0_split_exact`,
  `CStarAlgebra.LoopCStar.nk1_split_exact`, `CStarAlgebra.LoopCStar.nk0Equiv`,
  `CStarAlgebra.LoopCStar.nk1Equiv`: split loop sequence
  $0 \to SA \to LA \xrightarrow{\mathrm{ev}_0} A \to 0$ and induced $K$-theory direct sums.

## References

- B. Blackadar, *K-Theory for Operator Algebras*, Springer, 1986.
- M. Rørdam, F. Larsen, N. J. Laustsen, *An Introduction to K-Theory for $C^*$-Algebras*,
  Cambridge University Press, 2000.
- N. E. Wegge-Olsen, *K-Theory and $C^*$-Algebras*, Oxford University Press, 1993.
-/

public section

open scoped CStarAlgebra Topology

namespace CStarAlgebra

section Subalgebras

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- Closed nonunital $*$-subalgebra of continuous paths $f : [0, 1] \to A$ vanishing at $0$,
defined as an alias for the canonical `coneSubalgebra A`. -/
abbrev coneSubalg : NonUnitalStarSubalgebra ℂ C(unitInterval, A) :=
  coneSubalgebra A

/-- Closed nonunital $*$-subalgebra of continuous paths $f : [0, 1] \to A$ vanishing at $0, 1$,
defined as an alias for the canonical `suspSubalgebra A`. -/
abbrev suspSubalg : NonUnitalStarSubalgebra ℂ C(unitInterval, A) :=
  suspSubalgebra A

/-- Closed nonunital $*$-subalgebra of continuous loops $f : [0, 1] \to A$ with $f(0) = f(1)$. -/
@[expose] def loopSubalgebra : NonUnitalStarSubalgebra ℂ C(unitInterval, A) where
  carrier := {f | f 0 = f 1}
  mul_mem' {a b} ha hb := by
    change a 0 * b 0 = a 1 * b 1
    rw [ha, hb]
  add_mem' {a b} ha hb := by
    change a 0 + b 0 = a 1 + b 1
    rw [ha, hb]
  zero_mem' := rfl
  smul_mem' c {a} ha := by
    change c • a 0 = c • a 1
    rw [ha]
  star_mem' {a} ha := by
    change star (a 0) = star (a 1)
    rw [ha]

/-- Closedness of the cone $*$-subalgebra `coneSubalg A` in $C([0, 1], A)$. -/
theorem isClosed_coneSubalg : IsClosed (coneSubalg A : Set C(unitInterval, A)) :=
  isClosed_coneSubalgebra A

/-- Closedness of the suspension $*$-subalgebra `suspSubalg A` in $C([0, 1], A)$. -/
theorem isClosed_suspSubalg : IsClosed (suspSubalg A : Set C(unitInterval, A)) :=
  isClosed_suspSubalgebra A

/-- Closedness of the loop $*$-subalgebra `loopSubalgebra A` in $C([0, 1], A)$. -/
instance isClosed_loopSubalgebra : IsClosed (loopSubalgebra A : Set C(unitInterval, A)) :=
  isClosed_eq (continuous_eval_const 0) (continuous_eval_const 1)

end Subalgebras

/-! ### Wrapper Types: `Cone`, `Suspension`, and `LoopCStar` -/

/-- The **cone** $CA = \{f \in C([0, 1], A) \mid f(0) = 0\}$ over a nonunital $C^*$-algebra $A$,
backed by the canonical carrier `ConeCStar A`. -/
@[expose] def Cone (A : Type*) [NonUnitalCStarAlgebra A] : Type _ := ConeCStar A

/-- The **suspension** $SA = \{f \in C([0, 1], A) \mid f(0) = f(1) = 0\}$,
backed by the canonical carrier `SuspCStar A`. -/
@[expose] def Suspension (A : Type*) [NonUnitalCStarAlgebra A] : Type _ := SuspCStar A

/-- The **loop algebra** $LA = \{f \in C([0, 1], A) \mid f(0) = f(1)\}$. -/
@[expose] def LoopCStar (A : Type*) [NonUnitalCStarAlgebra A] : Type _ := loopSubalgebra A

section WrapperInstances

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- Canonical nonunital $C^*$-algebra structure on `Cone A` inherited from `ConeCStar A`. -/
noncomputable instance Cone.instNonUnitalCStarAlgebra :
    NonUnitalCStarAlgebra (Cone A) :=
  inferInstanceAs (NonUnitalCStarAlgebra (ConeCStar A))

/-- Spectral partial order on `Cone A`. -/
noncomputable instance Cone.instPartialOrder : PartialOrder (Cone A) :=
  CStarAlgebra.spectralOrder (Cone A)

/-- Spectral $*$-ordered ring structure on `Cone A`. -/
noncomputable instance Cone.instStarOrderedRing : StarOrderedRing (Cone A) :=
  CStarAlgebra.spectralOrderedRing (Cone A)

/-- Canonical nonunital $C^*$-algebra structure on `Suspension A` inherited from `SuspCStar A`. -/
noncomputable instance Suspension.instNonUnitalCStarAlgebra :
    NonUnitalCStarAlgebra (Suspension A) :=
  inferInstanceAs (NonUnitalCStarAlgebra (SuspCStar A))

/-- Spectral partial order on `Suspension A`. -/
noncomputable instance Suspension.instPartialOrder : PartialOrder (Suspension A) :=
  CStarAlgebra.spectralOrder (Suspension A)

/-- Spectral $*$-ordered ring structure on `Suspension A`. -/
noncomputable instance Suspension.instStarOrderedRing : StarOrderedRing (Suspension A) :=
  CStarAlgebra.spectralOrderedRing (Suspension A)

/-- Canonical nonunital $C^*$-algebra structure on `LoopCStar A` inherited from
`loopSubalgebra A`. -/
noncomputable instance LoopCStar.instNonUnitalCStarAlgebra :
    NonUnitalCStarAlgebra (LoopCStar A) :=
  inferInstanceAs (NonUnitalCStarAlgebra (loopSubalgebra A))

/-- Spectral partial order on `LoopCStar A`. -/
noncomputable instance LoopCStar.instPartialOrder : PartialOrder (LoopCStar A) :=
  CStarAlgebra.spectralOrder (LoopCStar A)

/-- Spectral $*$-ordered ring structure on `LoopCStar A`. -/
noncomputable instance LoopCStar.instStarOrderedRing : StarOrderedRing (LoopCStar A) :=
  CStarAlgebra.spectralOrderedRing (LoopCStar A)

end WrapperInstances

/-! ### Accessors, Coercions, and Extensionality -/

namespace Cone

section

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Underlying continuous map $f : [0, 1] \to A$ of an element of `Cone A`. -/
@[expose] def toContinuousMap (f : Cone A) : C(unitInterval, A) := Subtype.val f

/-- Constructor for `Cone A`. -/
@[expose] def mk (f : C(unitInterval, A)) (h0 : f 0 = 0) : Cone A := ⟨f, h0⟩

/-- Underlying continuous map of `Cone.mk f h0`. -/
@[simp] theorem toContinuousMap_mk (f : C(unitInterval, A)) (h0 : f 0 = 0) :
    (mk f h0).toContinuousMap = f := rfl

/-- Elements of `Cone A` vanish at $0$. -/
@[simp] theorem apply_zero (f : Cone A) : f.toContinuousMap 0 = 0 := f.property

/-- Pointwise extensionality for `Cone A`. -/
@[ext] theorem ext {f g : Cone A} (h : ∀ t, f.toContinuousMap t = g.toContinuousMap t) :
    f = g := Subtype.ext (ContinuousMap.ext h)

/-- `toContinuousMap` preserves `0`. -/
@[simp] theorem toContinuousMap_zero : (0 : Cone A).toContinuousMap = 0 := rfl

/-- `toContinuousMap` preserves addition. -/
@[simp] theorem toContinuousMap_add (f g : Cone A) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl

/-- `toContinuousMap` preserves subtraction. -/
@[simp] theorem toContinuousMap_sub (f g : Cone A) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap := rfl

/-- `toContinuousMap` preserves negation. -/
@[simp] theorem toContinuousMap_neg (f : Cone A) :
    (-f).toContinuousMap = -f.toContinuousMap := rfl

/-- `toContinuousMap` preserves multiplication. -/
@[simp] theorem toContinuousMap_mul (f g : Cone A) :
    (f * g).toContinuousMap = f.toContinuousMap * g.toContinuousMap := rfl

/-- `toContinuousMap` preserves complex scalar multiplication. -/
@[simp] theorem toContinuousMap_smul (c : ℂ) (f : Cone A) :
    (c • f).toContinuousMap = c • f.toContinuousMap := rfl

/-- `toContinuousMap` preserves the $*$-involution. -/
@[simp] theorem toContinuousMap_star (f : Cone A) :
    (star f).toContinuousMap = star f.toContinuousMap := rfl

/-- The norm on `Cone A` agrees with the supremum norm on $C([0, 1], A)$. -/
theorem norm_eq (f : Cone A) : ‖f‖ = ‖f.toContinuousMap‖ := rfl

/-- The distance on `Cone A` is the supremum norm of the pointwise difference. -/
theorem dist_eq (f g : Cone A) : dist f g = ‖f.toContinuousMap - g.toContinuousMap‖ :=
  dist_eq_norm f g

end

/-- Evaluation at $t = 1$: $\mathrm{ev}_1 : CA \to^{\star} A$. -/
@[expose] def evalOne (A : Type*) [NonUnitalCStarAlgebra A] : Cone A →⋆ₙₐ[ℂ] A :=
  coneEvalOne A

/-- Application formula for `evalOne A`. -/
@[simp] theorem evalOne_apply {A : Type*} [NonUnitalCStarAlgebra A] (f : Cone A) :
    evalOne A f = f.toContinuousMap 1 := rfl

/-- Surjectivity of evaluation at $1$, $\mathrm{ev}_1 : CA \to^{\star} A$. -/
theorem evalOne_surjective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Surjective (evalOne A) :=
  coneEvalOne_surjective A

/-- Non-vacuity: if $A$ is nontrivial, then the cone $CA$ is nontrivial. -/
theorem nontrivial (A : Type*) [NonUnitalCStarAlgebra A] [Nontrivial A] :
    Nontrivial (Cone A) :=
  ConeCStar.nontrivial A

/-- Functorial action of $\varphi : A \to^{\star} B$ on cones. -/
@[expose] def map {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) : Cone A →⋆ₙₐ[ℂ] Cone B :=
  ConeCStar.map φ

/-- Pointwise evaluation of `Cone.map φ f`. -/
@[simp] theorem map_apply {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) (f : Cone A) (t : unitInterval) :
    (map φ f).toContinuousMap t = φ (f.toContinuousMap t) := rfl

/-- Contraction homotopy $H_t(f)(s) = f(t \cdot s)$ on `Cone A`. -/
@[expose] def contractHomotopy (A : Type*) [NonUnitalCStarAlgebra A] (t : unitInterval) :
    Cone A →⋆ₙₐ[ℂ] Cone A :=
  coneHomotopy A t

/-- Pointwise evaluation of `contractHomotopy A t f`. -/
@[simp] theorem contractHomotopy_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (t : unitInterval) (f : Cone A) (s : unitInterval) :
    (contractHomotopy A t f).toContinuousMap s = f.toContinuousMap (t * s) := rfl

/-- At $t = 0$, the contraction homotopy on `Cone A` is the zero homomorphism. -/
theorem contractHomotopy_zero (A : Type*) [NonUnitalCStarAlgebra A] :
    contractHomotopy A 0 = 0 :=
  coneHomotopy_zero A

/-- At $t = 1$, the contraction homotopy on `Cone A` is the identity homomorphism. -/
theorem contractHomotopy_one (A : Type*) [NonUnitalCStarAlgebra A] :
    contractHomotopy A 1 = NonUnitalStarAlgHom.id ℂ (Cone A) :=
  coneHomotopy_one A

/-- Strong continuity of the contraction homotopy $t \mapsto H_t(f)$ on `Cone A`. -/
theorem continuous_contractHomotopy {A : Type*} [NonUnitalCStarAlgebra A] (f : Cone A) :
    Continuous (fun t : unitInterval ↦ contractHomotopy A t f) :=
  continuous_coneHomotopy A f

/-- The cone $CA$ has trivial $NK_0$. -/
theorem subsingleton_nk0 (A : Type*) [NonUnitalCStarAlgebra A] :
    Subsingleton (NK0 (Cone A)) :=
  ⟨fun x y ↦ (NonUnitalK0.cone_eq_zero A x).trans (NonUnitalK0.cone_eq_zero A y).symm⟩

/-- The cone $CA$ has trivial $NK_1$. -/
theorem subsingleton_nk1 (A : Type*) [NonUnitalCStarAlgebra A] :
    Subsingleton (NK1 (Cone A)) :=
  ⟨fun x y ↦ (NonUnitalK1.cone_eq_zero A x).trans (NonUnitalK1.cone_eq_zero A y).symm⟩

end Cone

namespace Suspension

section

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Underlying continuous map $f : [0, 1] \to A$ of an element of `Suspension A`. -/
@[expose] def toContinuousMap (f : Suspension A) : C(unitInterval, A) := Subtype.val f

/-- Constructor for `Suspension A`. -/
@[expose] def mk (f : C(unitInterval, A)) (h0 : f 0 = 0) (h1 : f 1 = 0) : Suspension A :=
  ⟨f, h0, h1⟩

/-- Underlying continuous map of `Suspension.mk f h0 h1`. -/
@[simp] theorem toContinuousMap_mk (f : C(unitInterval, A)) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    (mk f h0 h1).toContinuousMap = f := rfl

/-- Elements of `Suspension A` vanish at $0$. -/
@[simp] theorem apply_zero (f : Suspension A) : f.toContinuousMap 0 = 0 := f.property.1

/-- Elements of `Suspension A` vanish at $1$. -/
@[simp] theorem apply_one (f : Suspension A) : f.toContinuousMap 1 = 0 := f.property.2

/-- Pointwise extensionality for `Suspension A`. -/
@[ext] theorem ext {f g : Suspension A}
    (h : ∀ t, f.toContinuousMap t = g.toContinuousMap t) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

/-- `toContinuousMap` preserves `0`. -/
@[simp] theorem toContinuousMap_zero : (0 : Suspension A).toContinuousMap = 0 := rfl

/-- `toContinuousMap` preserves addition. -/
@[simp] theorem toContinuousMap_add (f g : Suspension A) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl

/-- `toContinuousMap` preserves subtraction. -/
@[simp] theorem toContinuousMap_sub (f g : Suspension A) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap := rfl

/-- `toContinuousMap` preserves negation. -/
@[simp] theorem toContinuousMap_neg (f : Suspension A) :
    (-f).toContinuousMap = -f.toContinuousMap := rfl

/-- `toContinuousMap` preserves multiplication. -/
@[simp] theorem toContinuousMap_mul (f g : Suspension A) :
    (f * g).toContinuousMap = f.toContinuousMap * g.toContinuousMap := rfl

/-- `toContinuousMap` preserves complex scalar multiplication. -/
@[simp] theorem toContinuousMap_smul (c : ℂ) (f : Suspension A) :
    (c • f).toContinuousMap = c • f.toContinuousMap := rfl

/-- `toContinuousMap` preserves the $*$-involution. -/
@[simp] theorem toContinuousMap_star (f : Suspension A) :
    (star f).toContinuousMap = star f.toContinuousMap := rfl

/-- The norm on `Suspension A` agrees with the supremum norm on $C([0, 1], A)$. -/
theorem norm_eq (f : Suspension A) : ‖f‖ = ‖f.toContinuousMap‖ := rfl

/-- The distance on `Suspension A` is the supremum norm of the pointwise difference. -/
theorem dist_eq (f g : Suspension A) :
    dist f g = ‖f.toContinuousMap - g.toContinuousMap‖ :=
  dist_eq_norm f g

end

/-- Canonical inclusion $SA \hookrightarrow CA$. -/
@[expose] def toCone (A : Type*) [NonUnitalCStarAlgebra A] : Suspension A →⋆ₙₐ[ℂ] Cone A :=
  suspToCone A

/-- Pointwise evaluation of `toCone A f`. -/
@[simp] theorem toCone_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (f : Suspension A) (t : unitInterval) :
    (toCone A f).toContinuousMap t = f.toContinuousMap t := rfl

/-- Injectivity of the canonical inclusion $SA \hookrightarrow CA$. -/
theorem toCone_injective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Injective (toCone A) :=
  suspToCone_injective A

/-- Exactness of $0 \to SA \to CA \xrightarrow{\mathrm{ev}_1} A \to 0$. -/
theorem cone_exact (A : Type*) [NonUnitalCStarAlgebra A] (f : Cone A) :
    Cone.evalOne A f = 0 ↔ ∃ g : Suspension A, toCone A g = f :=
  coneExact A f

/-- Functorial action of $\varphi : A \to^{\star} B$ on suspensions. -/
@[expose] def map {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) : Suspension A →⋆ₙₐ[ℂ] Suspension B :=
  SuspCStar.map φ

/-- Pointwise evaluation of `Suspension.map φ f`. -/
@[simp] theorem map_apply {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) (f : Suspension A) (t : unitInterval) :
    (map φ f).toContinuousMap t = φ (f.toContinuousMap t) := rfl

/-- Functoriality on identities: `Suspension.map id = id`. -/
@[simp] theorem map_id (A : Type*) [NonUnitalCStarAlgebra A] :
    map (NonUnitalStarAlgHom.id ℂ A) = NonUnitalStarAlgHom.id ℂ (Suspension A) :=
  SuspCStar.map_id A

section

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Functoriality on compositions: `Suspension.map (ψ ∘ φ) = Suspension.map ψ ∘ Suspension.map φ`.
-/
@[simp] theorem map_comp {B C : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  SuspCStar.map_comp ψ φ

/-- Suspension preserves injectivity of nonunital $*$-homomorphisms. -/
theorem map_injective {B : Type*} [NonUnitalCStarAlgebra B] {φ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) : Function.Injective (map φ) :=
  SuspCStar.map_injective hφ

/-- Piecewise-linear tent-function approximation shows that suspension preserves surjectivity. -/
theorem map_surjective {B : Type*} [NonUnitalCStarAlgebra B] {π : A →⋆ₙₐ[ℂ] B}
    (hπ : Function.Surjective π) : Function.Surjective (map π) :=
  SuspCStar.map_surjective hπ

/-- Suspension preserves exactness in the middle of a short exact sequence. -/
theorem map_exact {I B : Type*} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra B]
    {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    (f : Suspension A) :
    map π f = 0 ↔ ∃ g : Suspension I, map j g = f :=
  SuspCStar.exact hj hexact f

end

end Suspension

/-! ### The Natural Suspension Isomorphism `NK1 A ≃+ NK0 (Suspension A)` -/

section SuspensionIsomorphism

/-- The **cone connecting isomorphism** $NK_1(A) \xrightarrow{\sim} NK_0(SA)$ from the exact
sequence $0 \to SA \to CA \xrightarrow{\mathrm{ev}_1} A \to 0$. -/
@[expose] noncomputable def coneIndexEquiv (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    NK1 A ≃+ NK0 (Suspension A) := by
  refine AddEquiv.ofBijective
    (indexHom (Suspension.toCone_injective A) (Cone.evalOne_surjective A)
      (Suspension.cone_exact A)) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (indexHom_exact_at_nk1 (Suspension.toCone_injective A)
      (Cone.evalOne_surjective A) (Suspension.cone_exact A) x).mp hx
    have _ := Cone.subsingleton_nk1 A
    rw [Subsingleton.elim y 0, map_zero]
  · intro z
    have _ := Cone.subsingleton_nk0 A
    have hz : NK0.map (Suspension.toCone A) z = 0 := Subsingleton.elim _ 0
    exact (indexHom_exact_at_nk0 (Suspension.toCone_injective A)
      (Cone.evalOne_surjective A) (Suspension.cone_exact A) z).mp hz

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **Naturality of `coneIndexEquiv`**:
$NK_0(S\varphi) \circ \delta_A = \delta_B \circ NK_1(\varphi)$. -/
theorem coneIndexEquiv_natural (φ : A →⋆ₙₐ[ℂ] B) :
    (NK0.map (Suspension.map φ)).comp (coneIndexEquiv A).toAddMonoidHom =
      (coneIndexEquiv B).toAddMonoidHom.comp (NK1.map φ) := by
  exact indexHom_natural
    (Suspension.toCone_injective A) (Cone.evalOne_surjective A) (Suspension.cone_exact A)
    (Suspension.toCone_injective B) (Cone.evalOne_surjective B) (Suspension.cone_exact B)
    (fI := Suspension.map φ) (fA := Cone.map φ) (fB := φ)
    (NonUnitalStarAlgHom.ext fun _ ↦ Cone.ext fun _ ↦ rfl)
    (NonUnitalStarAlgHom.ext fun _ ↦ rfl)

end SuspensionIsomorphism

/-! ### The Split Loop Sequence $0 \to SA \to LA \xrightarrow{\mathrm{ev}_0} A \to 0$ -/

namespace LoopCStar

section

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Underlying continuous map $f : [0, 1] \to A$ of an element of `LoopCStar A`. -/
@[expose] def toContinuousMap (f : LoopCStar A) : C(unitInterval, A) := Subtype.val f

/-- Constructor for `LoopCStar A`. -/
@[expose] def mk (f : C(unitInterval, A)) (h : f 0 = f 1) : LoopCStar A := ⟨f, h⟩

/-- Underlying continuous map of `LoopCStar.mk f h`. -/
@[simp] theorem toContinuousMap_mk (f : C(unitInterval, A)) (h : f 0 = f 1) :
    (mk f h).toContinuousMap = f := rfl

/-- Boundary periodicity of an element of `LoopCStar A`: $f(0) = f(1)$. -/
theorem apply_zero_eq_one (f : LoopCStar A) : f.toContinuousMap 0 = f.toContinuousMap 1 :=
    f.property

/-- Pointwise extensionality for `LoopCStar A`. -/
@[ext] theorem ext {f g : LoopCStar A}
    (h : ∀ t, f.toContinuousMap t = g.toContinuousMap t) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

end

/-- Canonical inclusion $SA \hookrightarrow LA$. -/
@[expose] def ofSuspension (A : Type*) [NonUnitalCStarAlgebra A] :
    Suspension A →⋆ₙₐ[ℂ] LoopCStar A where
  toFun f := mk f.toContinuousMap (f.apply_zero.trans f.apply_one.symm)
  map_smul' _ _ := ext fun _ ↦ rfl
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl
  map_star' _ := ext fun _ ↦ rfl

/-- Pointwise evaluation of `ofSuspension A f`. -/
@[simp] theorem ofSuspension_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (f : Suspension A) (t : unitInterval) :
    (ofSuspension A f).toContinuousMap t = f.toContinuousMap t := rfl

/-- Injectivity of the canonical inclusion $SA \hookrightarrow LA$. -/
theorem ofSuspension_injective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Injective (ofSuspension A) := fun _ _ h ↦
  Suspension.ext fun t ↦ congrArg (fun g : LoopCStar A ↦ g.toContinuousMap t) h

/-- Evaluation at $t = 0$: $\mathrm{ev}_0 : LA \to^{\star} A$. -/
@[expose] def evalZero (A : Type*) [NonUnitalCStarAlgebra A] : LoopCStar A →⋆ₙₐ[ℂ] A where
  toFun f := f.toContinuousMap 0
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- Application formula for `evalZero A`. -/
@[simp] theorem evalZero_apply {A : Type*} [NonUnitalCStarAlgebra A] (f : LoopCStar A) :
    evalZero A f = f.toContinuousMap 0 := rfl

/-- Constant loop splitting $A \hookrightarrow LA$. -/
@[expose] def const (A : Type*) [NonUnitalCStarAlgebra A] : A →⋆ₙₐ[ℂ] LoopCStar A where
  toFun a := mk (ContinuousMap.const unitInterval a) rfl
  map_smul' _ _ := ext fun _ ↦ rfl
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl
  map_star' _ := ext fun _ ↦ rfl

/-- Pointwise evaluation of the constant loop `const A a`. -/
@[simp] theorem const_apply {A : Type*} [NonUnitalCStarAlgebra A] (a : A) (t : unitInterval) :
    (const A a).toContinuousMap t = a := rfl

/-- Section identity $\mathrm{ev}_0 \circ \mathrm{const} = \mathrm{id}_A$. -/
theorem evalZero_comp_const (A : Type*) [NonUnitalCStarAlgebra A] :
    (evalZero A).comp (const A) = NonUnitalStarAlgHom.id ℂ A :=
  NonUnitalStarAlgHom.ext fun _ ↦ rfl

/-- Non-vacuity: if $A$ is nontrivial, then the loop algebra $LA$ is nontrivial. -/
theorem nontrivial (A : Type*) [NonUnitalCStarAlgebra A] [Nontrivial A] :
    Nontrivial (LoopCStar A) :=
  Function.Injective.nontrivial (f := const A) fun _ _ h ↦ by
    simpa only [evalZero_apply, const_apply] using congrArg (evalZero A) h

/-- Exactness of $0 \to SA \to LA \xrightarrow{\mathrm{ev}_0} A \to 0$. -/
theorem loop_exact (A : Type*) [NonUnitalCStarAlgebra A] (f : LoopCStar A) :
    evalZero A f = 0 ↔ ∃ g : Suspension A, ofSuspension A g = f := by
  refine ⟨fun h0 ↦ ⟨Suspension.mk f.toContinuousMap h0 (f.apply_zero_eq_one.symm.trans h0),
    ext fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨g, rfl⟩
  exact g.apply_zero

/-- Functorial action of $\varphi : A \to^{\star} B$ on loop algebras. -/
@[expose] def map {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) : LoopCStar A →⋆ₙₐ[ℂ] LoopCStar B where
  toFun f := mk ⟨fun t ↦ φ (f.toContinuousMap t),
      (map_continuous φ).comp f.toContinuousMap.continuous_toFun⟩
    (by change φ (f.toContinuousMap 0) = φ (f.toContinuousMap 1); rw [f.apply_zero_eq_one])
  map_smul' c f := ext fun t ↦ map_smul φ c (f.toContinuousMap t)
  map_zero' := ext fun _ ↦ map_zero φ
  map_add' f g := ext fun t ↦ map_add φ (f.toContinuousMap t) (g.toContinuousMap t)
  map_mul' f g := ext fun t ↦ map_mul φ (f.toContinuousMap t) (g.toContinuousMap t)
  map_star' f := ext fun t ↦ map_star φ (f.toContinuousMap t)

/-- Pointwise evaluation of `LoopCStar.map φ f`. -/
@[simp] theorem map_apply {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) (f : LoopCStar A) (t : unitInterval) :
    (map φ f).toContinuousMap t = φ (f.toContinuousMap t) := rfl

/-- Split exactness of $NK_0$ for $0 \to SA \to LA \xrightarrow{\mathrm{ev}_0} A \to 0$. -/
@[nolint unusedArguments]
theorem nk0_split_exact (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Function.Injective (NK0.map (ofSuspension A)) ∧
      Function.Surjective (NK0.map (evalZero A)) ∧
      (∀ g : NK0 (LoopCStar A), NK0.map (evalZero A) g = 0 ↔
        ∃ x : NK0 (Suspension A), NK0.map (ofSuspension A) x = g) :=
  CStarAlgebra.nk0_split_exact (ofSuspension_injective A) (loop_exact A) (evalZero_comp_const A)

/-- Split exactness of $NK_1$ for $0 \to SA \to LA \xrightarrow{\mathrm{ev}_0} A \to 0$. -/
theorem nk1_split_exact (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Function.Injective (NK1.map (ofSuspension A)) ∧
      Function.Surjective (NK1.map (evalZero A)) ∧
      (∀ g : NK1 (LoopCStar A), NK1.map (evalZero A) g = 0 ↔
        ∃ x : NK1 (Suspension A), NK1.map (ofSuspension A) x = g) :=
  CStarAlgebra.nk1_split_exact (ofSuspension_injective A) (loop_exact A) (evalZero_comp_const A)

/-- Direct-sum decomposition $NK_0(LA) \simeq_+ NK_0(SA) \times NK_0(A)$. -/
@[expose] noncomputable def nk0Equiv (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    NK0 (Suspension A) × NK0 A ≃+ NK0 (LoopCStar A) := by
  have ⟨hinj, _, hex⟩ := nk0_split_exact A
  let φ : NK0 (Suspension A) × NK0 A →+ NK0 (LoopCStar A) :=
    { toFun := fun p ↦ NK0.map (ofSuspension A) p.1 + NK0.map (const A) p.2
      map_zero' := by simp
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel }
  have hcomp_id : ∀ y : NK0 A, NK0.map (evalZero A) (NK0.map (const A) y) = y := fun y ↦ by
    rw [← AddMonoidHom.comp_apply, ← NK0.map_comp, evalZero_comp_const, NK0.map_id,
      AddMonoidHom.id_apply]
  have hcomp_zero : ∀ x : NK0 (Suspension A),
      NK0.map (evalZero A) (NK0.map (ofSuspension A) x) = 0 := fun x ↦
    (hex _).mpr ⟨x, rfl⟩
  refine AddEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    have hy : y = 0 := by
      have h0 := congrArg (NK0.map (evalZero A)) hxy
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_zero,
        hcomp_zero, zero_add, hcomp_id] at h0
      exact h0
    subst hy
    have hx : x = 0 := hinj (by simpa [φ] using hxy)
    exact Prod.ext hx rfl
  · intro g
    let y := NK0.map (evalZero A) g
    have hdiff : NK0.map (evalZero A) (g - NK0.map (const A) y) = 0 := by
      rw [map_sub, hcomp_id, sub_self]
    obtain ⟨x, hx⟩ := (hex _).mp hdiff
    refine ⟨(x, y), ?_⟩
    change NK0.map (ofSuspension A) x + NK0.map (const A) y = g
    rw [hx, sub_add_cancel]

/-- Direct-sum decomposition $NK_1(LA) \simeq_+ NK_1(SA) \times NK_1(A)$. -/
@[expose] noncomputable def nk1Equiv (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    NK1 (Suspension A) × NK1 A ≃+ NK1 (LoopCStar A) := by
  have ⟨hinj, _, hex⟩ := nk1_split_exact A
  let φ : NK1 (Suspension A) × NK1 A →+ NK1 (LoopCStar A) :=
    { toFun := fun p ↦ NK1.map (ofSuspension A) p.1 + NK1.map (const A) p.2
      map_zero' := by simp
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel }
  have hcomp_id : ∀ y : NK1 A, NK1.map (evalZero A) (NK1.map (const A) y) = y := fun y ↦ by
    rw [← AddMonoidHom.comp_apply, ← NK1.map_comp, evalZero_comp_const, NK1.map_id,
      AddMonoidHom.id_apply]
  have hcomp_zero : ∀ x : NK1 (Suspension A),
      NK1.map (evalZero A) (NK1.map (ofSuspension A) x) = 0 := fun x ↦
    (hex _).mpr ⟨x, rfl⟩
  refine AddEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    have hy : y = 0 := by
      have h0 := congrArg (NK1.map (evalZero A)) hxy
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_zero,
        hcomp_zero, zero_add, hcomp_id] at h0
      exact h0
    subst hy
    have hx : x = 0 := hinj (by simpa [φ] using hxy)
    exact Prod.ext hx rfl
  · intro g
    let y := NK1.map (evalZero A) g
    have hdiff : NK1.map (evalZero A) (g - NK1.map (const A) y) = 0 := by
      rw [map_sub, hcomp_id, sub_self]
    obtain ⟨x, hx⟩ := (hex _).mp hdiff
    refine ⟨(x, y), ?_⟩
    change NK1.map (ofSuspension A) x + NK1.map (const A) y = g
    rw [hx, sub_add_cancel]

end LoopCStar

end CStarAlgebra
