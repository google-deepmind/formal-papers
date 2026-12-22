module

public import PaperLib.Algebra.Order.DimensionGroup
public import PaperLib.Analysis.OperatorAlgebraClassification.ProjectionMonoid
public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import PaperLib.Analysis.VonNeumannAlgebra.EndomorphismSector
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Ordered $K_0$-Groups, Stably Finite Algebras, and Tracial State Pairing

For a $*$-semiring $A$, `StarProjection.OrderedK0 A` is the additive Grothendieck group of
`StarProjection.ProjectionMonoid A` ($\mathcal{V}(A)$), equipped with its positive cone
`StarProjection.positiveCone A`, translation-invariant preorder `StarProjection.k0Preorder A`,
unit class `StarProjection.k0Unit A`, and scale `StarProjection.k0Scale A`.

## Main declarations

- `StarProjection.OrderedK0`, `StarProjection.toOrderedK0`, `StarProjection.k0OfProj`,
  `StarProjection.k0OfLevelOne`, `StarProjection.positiveCone`, `StarProjection.k0Preorder`,
  `StarProjection.k0Unit`, `StarProjection.k0Scale`, `StarProjection.OrderedK0.map`,
  `StarProjection.OrderedK0.congr`, `StarProjection.OrderedK0.prodAddEquiv`: $K_0(A)$, positive
  cone, scale, functoriality, inner unitary triviality, and binary product decomposition.
- `StarProjection.exists_eq_k0OfProj_sub_k0OfProj`,
  `StarProjection.exists_eq_k0OfProj_sub_and_bounds`, `StarProjection.IsStablyFinite`,
  `StarProjection.isPointed_positiveCone_of_isStablyFinite`,
  `StarProjection.isOrderUnit_toCone_k0Unit`, `StarProjection.k0Unit_ne_zero_of_isStablyFinite`,
  `StarProjection.k0OfLevelOne_one_sub_mul_star_eq_zero`,
  `StarProjection.k0Unit_eq_zero_of_isCuntzFamily`, `StarProjection.k0Unit_lp_l2_eq_zero`:
  difference bounds, pointedness under stable finiteness, and infinite-projection collapse.
- `PositiveLinearMap.matrixTraceSum`, `PositiveLinearMap.IsTracialState.k0TraceHom`,
  `PositiveLinearMap.IsTracialState.existsUnique_k0TraceHom`,
  `PositiveLinearMap.IsTracialState.k0DimensionState`,
  `PositiveLinearMap.IsTracialState.k0TraceHom_k0OfProj_pos_of_isFaithful`,
  `PositiveLinearMap.IsTracialState.isStablyFinite_of_isFaithful`: tracial pairing $K_0(\tau)$.
-/

@[expose] public section
open scoped Matrix ComplexOrder

namespace StarProjection

/-! ### Operator-Algebraic $K_0$, Positive Cone, Scale, and Functoriality -/

/-- The operator-algebraic $K_0$-group $K_0(A) \coloneqq \mathrm{Groth}(\mathcal{V}(A))$. -/
def OrderedK0 (A : Type*) [NonUnitalSemiring A] [StarRing A] : Type _ :=
  Algebra.GrothendieckAddGroup (ProjectionMonoid A)

namespace OrderedK0

/-- Additive commutative group structure on `OrderedK0 A`. -/
instance instAddCommGroup (A : Type*) [NonUnitalSemiring A] [StarRing A] :
    AddCommGroup (OrderedK0 A) :=
  inferInstanceAs (AddCommGroup (Algebra.GrothendieckAddGroup (ProjectionMonoid A)))

end OrderedK0

section NonUnitalSemiring
variable {A B C : Type*} [NonUnitalSemiring A] [StarRing A]
  [NonUnitalSemiring B] [StarRing B] [NonUnitalSemiring C] [StarRing C]
/-- Canonical additive monoid homomorphism $\iota_A : \mathcal{V}(A) \to K_0(A)$. -/
def toOrderedK0 : ProjectionMonoid A →+ OrderedK0 A := Algebra.GrothendieckAddGroup.of

/-- Definitional equation for `StarProjection.toOrderedK0`. -/
lemma toOrderedK0_def :
    (toOrderedK0 : ProjectionMonoid A →+ OrderedK0 A) = Algebra.GrothendieckAddGroup.of := rfl

/-- Grothendieck cancellation criterion: $\iota_A(x) = \iota_A(y)$ iff $x + z = y + z$ for some
$z \in \mathcal{V}(A)$. -/
lemma toOrderedK0_eq_toOrderedK0_iff {x y : ProjectionMonoid A} :
    toOrderedK0 x = toOrderedK0 y ↔ ∃ z : ProjectionMonoid A, x + z = y + z := by
  let L := AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ProjectionMonoid A))
  refine L.eq_iff_exists.trans ?_
  simp only [Subtype.exists, AddSubmonoid.mem_top, exists_true_left]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by simpa [add_comm] using hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, by simpa [add_comm] using hc⟩⟩

/-- Every element of `OrderedK0 A` is a formal difference $\iota_A(a) - \iota_A(b)$. -/
lemma exists_toOrderedK0_sub (g : OrderedK0 A) :
    ∃ a b : ProjectionMonoid A, g = toOrderedK0 a - toOrderedK0 b := by
  obtain ⟨⟨a, s⟩, hs⟩ :=
    (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ProjectionMonoid A))).surj g
  exact ⟨a, s.val, eq_sub_of_add_eq hs⟩

/-- Lift $f : \mathcal{V}(A) \to G$ into an abelian group $G$ uniquely along `toOrderedK0`. -/
noncomputable def OrderedK0.lift {G : Type*} [AddCommGroup G]
    (f : ProjectionMonoid A →+ G) : OrderedK0 A →+ G := Algebra.GrothendieckAddGroup.lift f

/-- Evaluating `OrderedK0.lift f` on `toOrderedK0 x` recovers `f x`. -/
@[simp, grind =] lemma OrderedK0.lift_toOrderedK0 {G : Type*} [AddCommGroup G]
    (f : ProjectionMonoid A →+ G) (x : ProjectionMonoid A) :
    OrderedK0.lift f (toOrderedK0 x) = f x :=
  congrFun (congrArg DFunLike.coe (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f)) x

/-- Homomorphism extensionality on `OrderedK0 A`: two group maps agreeing on `toOrderedK0` are
equal. -/
lemma OrderedK0.hom_ext {G : Type*} [AddCommGroup G] {f₁ f₂ : OrderedK0 A →+ G}
    (h : ∀ x : ProjectionMonoid A, f₁ (toOrderedK0 x) = f₂ (toOrderedK0 x)) : f₁ = f₂ :=
  Algebra.GrothendieckAddGroup.lift.symm.injective (AddMonoidHom.ext h)

/-- $K_0$-class $[n, p]_0 \coloneqq \iota_A([n, p]) \in K_0(A)$ of a matrix projection $p$. -/
def k0OfProj {n : ℕ} (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) : OrderedK0 A :=
  toOrderedK0 (ProjectionMonoid.ofProj p hp)

/-- Definitional equation for `StarProjection.k0OfProj`. -/
lemma k0OfProj_def {n : ℕ} (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) :
    k0OfProj p hp = toOrderedK0 (ProjectionMonoid.ofProj p hp) := rfl

/-- The $K_0$-class of the $n \times n$ zero projection vanishes. -/
@[simp, grind =] lemma k0OfProj_zero (n : ℕ) :
    k0OfProj (0 : Matrix (Fin n) (Fin n) A) (.zero _) = 0 := by
  rw [k0OfProj_def, ProjectionMonoid.ofProj_zero, map_zero]

/-- Orthogonal additivity $[n, p + q]_0 = [n, p]_0 + [n, q]_0$ when $p q = 0$. -/
lemma k0OfProj_add_of_mul_eq_zero {n : ℕ} {p q : Matrix (Fin n) (Fin n) A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0) :
    k0OfProj (p + q) (hp.add hq hpq) = k0OfProj p hp + k0OfProj q hq := by
  rw [k0OfProj_def, ProjectionMonoid.ofProj_add_of_mul_eq_zero hp hq hpq, map_add,
    ← k0OfProj_def, ← k0OfProj_def]

/-- Murray–von Neumann equivalent matrix projections have equal classes in `OrderedK0 A`. -/
lemma k0OfProj_eq_of_murrayVonNeumannEquiv {n : ℕ} {p q : Matrix (Fin n) (Fin n) A}
    {hp : IsStarProjection p} {hq : IsStarProjection q} (h : MurrayVonNeumannEquiv p q) :
    k0OfProj p hp = k0OfProj q hq := by
  rw [k0OfProj_def, k0OfProj_def, ProjectionMonoid.ofProj_eq_of_murrayVonNeumannEquiv h]

/-- Level-$1$ $K_0$-class $[p]_0 \coloneqq [1, \mathrm{diag}(p)]_0 \in K_0(A)$. -/
def k0OfLevelOne (p : A) (hp : IsStarProjection p) : OrderedK0 A :=
  k0OfProj (Matrix.of fun _ _ : Fin 1 ↦ p) (MatrixProjection.isStarProjection_finOne hp)

/-- Definitional equation for `StarProjection.k0OfLevelOne`. -/
lemma k0OfLevelOne_def (p : A) (hp : IsStarProjection p) :
    k0OfLevelOne p hp =
      k0OfProj (Matrix.of fun _ _ : Fin 1 ↦ p) (MatrixProjection.isStarProjection_finOne hp) := rfl

/-- The level-$1$ $K_0$-class of $0 \in A$ vanishes. -/
@[simp, grind =] lemma k0OfLevelOne_zero : k0OfLevelOne (0 : A) (.zero A) = 0 := by
  have hz : (Matrix.of fun _ _ : Fin 1 ↦ (0 : A)) = 0 := Matrix.ext fun _ _ ↦ rfl
  rw [k0OfLevelOne_def, k0OfProj_def, ProjectionMonoid.ofProj_eq_zero_iff.mpr hz, map_zero]

/-- Murray–von Neumann equivalent projections in $A$ have equal level-$1$ $K_0$-classes. -/
lemma k0OfLevelOne_eq_of_murrayVonNeumannEquiv {p q : A}
    {hp : IsStarProjection p} {hq : IsStarProjection q} (h : MurrayVonNeumannEquiv p q) :
    k0OfLevelOne p hp = k0OfLevelOne q hq := by
  rcases h with ⟨v, hvp, hvq⟩
  refine k0OfProj_eq_of_murrayVonNeumannEquiv ⟨Matrix.of fun _ _ : Fin 1 ↦ v, ?_, ?_⟩ <;>
    (ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [Matrix.mul_apply, hvp, hvq])

/-- Orthogonal additivity $[p + q]_0 = [p]_0 + [q]_0$ for level-$1$ projections with $p q = 0$. -/
lemma k0OfLevelOne_add_of_mul_eq_zero {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0) :
    k0OfLevelOne (p + q) (hp.add hq hpq) = k0OfLevelOne p hp + k0OfLevelOne q hq := by
  let P₁ : Matrix (Fin 1) (Fin 1) A := Matrix.of fun _ _ ↦ p
  let Q₁ : Matrix (Fin 1) (Fin 1) A := Matrix.of fun _ _ ↦ q
  have hP₁ := MatrixProjection.isStarProjection_finOne hp
  have hQ₁ := MatrixProjection.isStarProjection_finOne hq
  have hPQ : P₁ * Q₁ = 0 := Matrix.ext fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [P₁, Q₁, Matrix.mul_apply, hpq]
  rw [k0OfLevelOne_def, k0OfLevelOne_def, k0OfLevelOne_def,
    ← k0OfProj_add_of_mul_eq_zero hP₁ hQ₁ hPQ]
  exact k0OfProj_eq_of_murrayVonNeumannEquiv
    ((Matrix.ext fun _ _ ↦ rfl : Matrix.of (fun _ _ : Fin 1 ↦ p + q) = P₁ + Q₁) ▸
      murrayVonNeumannEquiv_refl (hP₁.add hQ₁ hPQ))

variable (A) in
/-- Positive cone $K_0(A)_+ \coloneqq \mathrm{im}(\iota_A) \subseteq K_0(A)$. -/
def positiveCone : AddSubmonoid (OrderedK0 A) := AddMonoidHom.mrange (toOrderedK0 (A := A))

variable (A) in
/-- Definitional equation for `StarProjection.positiveCone`. -/
lemma positiveCone_def : positiveCone A = AddMonoidHom.mrange (toOrderedK0 (A := A)) := rfl

/-- Membership characterization for `positiveCone A` in terms of `ProjectionMonoid A`. -/
@[grind =] lemma mem_positiveCone_iff {g : OrderedK0 A} :
    g ∈ positiveCone A ↔ ∃ x : ProjectionMonoid A, toOrderedK0 x = g := Iff.rfl

/-- Membership characterization for `positiveCone A` in terms of explicit matrix projections. -/
lemma mem_positiveCone_iff_exists_proj {g : OrderedK0 A} :
    g ∈ positiveCone A ↔
      ∃ (n : ℕ) (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p), k0OfProj p hp = g :=
  ⟨fun ⟨x, hx⟩ ↦ ProjectionMonoid.ind (fun P hP ↦ ⟨P.size, P.proj, P.isStarProjection, hP⟩) x hx,
   fun ⟨_, p, hp, h⟩ ↦ ⟨ProjectionMonoid.ofProj p hp, h⟩⟩

/-- Every element of the image of `toOrderedK0` belongs to `positiveCone A`. -/
@[simp] lemma toOrderedK0_mem_positiveCone (x : ProjectionMonoid A) :
    toOrderedK0 x ∈ positiveCone A := ⟨x, rfl⟩

/-- Every matrix projection class `k0OfProj p hp` belongs to `positiveCone A`. -/
@[simp] lemma k0OfProj_mem_positiveCone {n : ℕ} (p : Matrix (Fin n) (Fin n) A)
    (hp : IsStarProjection p) : k0OfProj p hp ∈ positiveCone A :=
  ⟨ProjectionMonoid.ofProj p hp, rfl⟩

/-- Every level-$1$ projection class `k0OfLevelOne p hp` belongs to `positiveCone A`. -/
@[simp] lemma k0OfLevelOne_mem_positiveCone (p : A) (hp : IsStarProjection p) :
    k0OfLevelOne p hp ∈ positiveCone A := k0OfProj_mem_positiveCone _ _

variable (A) in
/-- Translation-invariant cone preorder $x \le y \iff y - x \in K_0(A)_+$ on `OrderedK0 A`. -/
@[instance_reducible] def k0Preorder : Preorder (OrderedK0 A) where
  le x y := y - x ∈ positiveCone A
  le_refl x := by rw [sub_self]; exact (positiveCone A).zero_mem
  le_trans _ _ _ hxy hyz := by simpa [sub_add_sub_cancel] using (positiveCone A).add_mem hyz hxy

/-- Characterization of `k0Preorder A` as difference membership in `positiveCone A`. -/
@[grind =] lemma k0Preorder_le_iff {x y : OrderedK0 A} :
    (k0Preorder A).le x y ↔ y - x ∈ positiveCone A := Iff.rfl

/-- Every element $g \in K_0(A)$ equals $[n, p]_0 - [n, q]_0$ at some common matrix size $n$. -/
theorem exists_eq_k0OfProj_sub_k0OfProj (g : OrderedK0 A) :
    ∃ (n : ℕ) (p q : Matrix (Fin n) (Fin n) A)
      (hp : IsStarProjection p) (hq : IsStarProjection q),
      g = k0OfProj p hp - k0OfProj q hq := by
  obtain ⟨a, b, hab⟩ := exists_toOrderedK0_sub g
  refine ProjectionMonoid.ind (fun P ↦ ProjectionMonoid.ind (fun Q hPQ ↦ ?_) b) a hab
  let P' := P.pad Q.size; let Q' := (MatrixProjection.zeroOfSize P.size).blockSum Q
  have hP' : toOrderedK0 (ProjectionMonoid.mk P) = k0OfProj P'.proj P'.isStarProjection := by
    change toOrderedK0 (ProjectionMonoid.mk P) = toOrderedK0 (ProjectionMonoid.mk (P.pad Q.size))
    rw [ProjectionMonoid.mk_pad]
  have hz : ProjectionMonoid.mk (MatrixProjection.zeroOfSize P.size : MatrixProjection A) = 0 :=
    ProjectionMonoid.mk_eq_zero_iff.mpr rfl
  have hQ' : toOrderedK0 (ProjectionMonoid.mk Q) = k0OfProj Q'.proj Q'.isStarProjection := by
    change toOrderedK0 (ProjectionMonoid.mk Q) =
      toOrderedK0 (ProjectionMonoid.mk (MatrixProjection.zeroOfSize P.size) + ProjectionMonoid.mk Q)
    rw [hz, zero_add]
  exact ⟨P.size + Q.size, P'.proj, Q'.proj, P'.isStarProjection, Q'.isStarProjection,
    by rw [hPQ, hP', hQ']; rfl⟩

/-- The positive cone generates `OrderedK0 A`: $K_0(A) = K_0(A)_+ - K_0(A)_+$. -/
theorem exists_eq_sub_mem_positiveCone (g : OrderedK0 A) :
    ∃ a ∈ positiveCone A, ∃ b ∈ positiveCone A, g = a - b := by
  obtain ⟨_, p, q, hp, hq, rfl⟩ := exists_eq_k0OfProj_sub_k0OfProj g
  exact ⟨_, k0OfProj_mem_positiveCone p hp, _, k0OfProj_mem_positiveCone q hq, rfl⟩

namespace OrderedK0
/-- Functorial group homomorphism $K_0(\varphi) : K_0(A) \to K_0(B)$ induced by $\varphi$. -/
noncomputable def map {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B]
    (φ : F) : OrderedK0 A →+ OrderedK0 B := lift (toOrderedK0.comp (ProjectionMonoid.map φ))

/-- Definitional equation for `OrderedK0.map`. -/
lemma map_def {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B]
    (φ : F) : map φ = lift (toOrderedK0.comp (ProjectionMonoid.map φ)) := rfl

/-- Compatibility of `OrderedK0.map` with `toOrderedK0` and `ProjectionMonoid.map`. -/
@[simp, grind =] lemma map_toOrderedK0 {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] (φ : F) (x : ProjectionMonoid A) :
    map φ (toOrderedK0 x) = toOrderedK0 (ProjectionMonoid.map φ x) := lift_toOrderedK0 _ x

/-- Evaluation of `OrderedK0.map` on a matrix projection class `k0OfProj p hp`. -/
@[simp, grind =] lemma map_k0OfProj {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] (φ : F) {n : ℕ} (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) :
    map φ (k0OfProj p hp) =
      k0OfProj (p.map φ) (MatrixProjection.isStarProjection_map_matrix φ hp) :=
  map_toOrderedK0 φ (ProjectionMonoid.ofProj p hp)

/-- Evaluation of `OrderedK0.map` on a level-$1$ projection class `k0OfLevelOne p hp`. -/
@[simp, grind =] lemma map_k0OfLevelOne {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] (φ : F) (p : A) (hp : IsStarProjection p) :
    map φ (k0OfLevelOne p hp) = k0OfLevelOne (φ p) (hp.map φ) := by
  rw [k0OfLevelOne_def, map_k0OfProj]
  exact congrArg toOrderedK0 (ProjectionMonoid.ofProj_eq_ofProj_iff.mpr (StablyEquiv.refl _))

/-- Every induced map `OrderedK0.map φ` preserves `positiveCone`. -/
lemma map_mem_positiveCone {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] (φ : F) {g : OrderedK0 A} (hg : g ∈ positiveCone A) :
    map φ g ∈ positiveCone B := by
  rcases hg with ⟨x, rfl⟩; rw [map_toOrderedK0]; exact toOrderedK0_mem_positiveCone _

/-- Pointwise equal $*$-homomorphisms induce identical homomorphisms on `OrderedK0 A`. -/
lemma map_congr {F G : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B]
    [FunLike G A B] [NonUnitalRingHomClass G A B] [StarHomClass G A B] {φ : F} {ψ : G}
    (h : ∀ a : A, φ a = ψ a) : OrderedK0.map φ = OrderedK0.map ψ :=
  hom_ext fun x ↦ by rw [map_toOrderedK0, map_toOrderedK0, ProjectionMonoid.map_congr h]

/-- Identity functoriality $K_0(\mathrm{id}_A) = \mathrm{id}_{K_0(A)}$. -/
@[simp] theorem map_id : map (NonUnitalStarRingHom.id A) = AddMonoidHom.id (OrderedK0 A) :=
  hom_ext fun _ ↦ by simp

/-- Composition functoriality $K_0(\psi \circ \varphi) = K_0(\psi) \circ K_0(\varphi)$. -/
@[simp] theorem map_comp (ψ : B →⋆ₙ+* C) (φ : A →⋆ₙ+* B) :
    OrderedK0.map (ψ.comp φ) = (OrderedK0.map ψ).comp (OrderedK0.map φ) := hom_ext fun _ ↦ by simp

/-- Additive group isomorphism $K_0(A) \simeq_+ K_0(B)$ induced by $e : A \simeq^{\star}_+ B$. -/
noncomputable def congr (e : A ≃⋆+* B) : OrderedK0 A ≃+ OrderedK0 B where
  toFun := map e
  invFun := map e.symm
  left_inv g := DFunLike.congr_fun (hom_ext (f₁ := (map e.symm).comp (map e)) (f₂ := .id _)
    fun x ↦ by simpa using congrArg toOrderedK0 ((ProjectionMonoid.congr e).left_inv x)) g
  right_inv h := DFunLike.congr_fun (hom_ext (f₁ := (map e).comp (map e.symm)) (f₂ := .id _)
    fun y ↦ by simpa using congrArg toOrderedK0 ((ProjectionMonoid.congr e).right_inv y)) h
  map_add' := (map e).map_add'

/-- Evaluation of `OrderedK0.congr e` coincides with `OrderedK0.map e`. -/
@[simp, grind =] lemma congr_apply (e : A ≃⋆+* B) (g : OrderedK0 A) : congr e g = map e g := rfl

/-- Evaluation of `(OrderedK0.congr e).symm` coincides with `OrderedK0.map e.symm`. -/
@[simp, grind =] lemma congr_symm_apply (e : A ≃⋆+* B) (h : OrderedK0 B) :
    (congr e).symm h = map e.symm h := rfl

/-- A $*$-ring equivalence preserves and reflects membership in `positiveCone` under `map`. -/
@[simp] lemma map_starRingEquiv_mem_positiveCone_iff (e : A ≃⋆+* B) {g : OrderedK0 A} :
    map e g ∈ positiveCone B ↔ g ∈ positiveCone A :=
  ⟨fun hg ↦ by
    have h1 := map_mem_positiveCone e.symm hg
    rwa [← congr_symm_apply, ← congr_apply, AddEquiv.symm_apply_apply] at h1,
   map_mem_positiveCone e⟩

/-- `OrderedK0.congr e` preserves and reflects membership in `positiveCone`. -/
lemma congr_mem_positiveCone_iff (e : A ≃⋆+* B) {g : OrderedK0 A} :
    congr e g ∈ positiveCone B ↔ g ∈ positiveCone A :=
  map_starRingEquiv_mem_positiveCone_iff e

/-- Additive group isomorphism $K_0(A) \simeq_+ K_0(B)$ induced by $e : A \simeq_{\star a}[R] B$. -/
noncomputable def congrStarAlgEquiv {R : Type*} [Monoid R] [DistribMulAction R A]
    [DistribMulAction R B] (e : A ≃⋆ₐ[R] B) : OrderedK0 A ≃+ OrderedK0 B := congr e.toStarRingEquiv

/-- Evaluation of `OrderedK0.congrStarAlgEquiv e` coincides with `OrderedK0.map e`. -/
@[simp, grind =] lemma congrStarAlgEquiv_apply {R : Type*} [Monoid R] [DistribMulAction R A]
    [DistribMulAction R B] (e : A ≃⋆ₐ[R] B) (g : OrderedK0 A) :
    congrStarAlgEquiv e g = map e g := rfl

/-- Evaluation of `(OrderedK0.congrStarAlgEquiv e).symm` coincides with `OrderedK0.map e.symm`. -/
@[simp, grind =] lemma congrStarAlgEquiv_symm_apply {R : Type*} [Monoid R] [DistribMulAction R A]
    [DistribMulAction R B] (e : A ≃⋆ₐ[R] B) (h : OrderedK0 B) :
    (congrStarAlgEquiv e).symm h = map e.symm h := rfl

/-- A $*$-algebra equivalence preserves and reflects membership in `positiveCone` under `map`. -/
@[simp] lemma map_starAlgEquiv_mem_positiveCone_iff {R : Type*} [Monoid R] [DistribMulAction R A]
    [DistribMulAction R B] (e : A ≃⋆ₐ[R] B) {g : OrderedK0 A} :
    map e g ∈ positiveCone B ↔ g ∈ positiveCone A :=
  map_starRingEquiv_mem_positiveCone_iff e.toStarRingEquiv

/-- `OrderedK0.congrStarAlgEquiv e` preserves and reflects membership in `positiveCone`. -/
lemma congrStarAlgEquiv_mem_positiveCone_iff {R : Type*} [Monoid R] [DistribMulAction R A]
    [DistribMulAction R B] (e : A ≃⋆ₐ[R] B) {g : OrderedK0 A} :
    congrStarAlgEquiv e g ∈ positiveCone B ↔ g ∈ positiveCone A :=
  map_starAlgEquiv_mem_positiveCone_iff e

/-- Canonical binary product decomposition $K_0(A \times B) \simeq_+ K_0(A) \times K_0(B)$. -/
noncomputable def prodAddEquiv : OrderedK0 (A × B) ≃+ OrderedK0 A × OrderedK0 B :=
  let fwd := (map (ProjectionMonoid.fstStarRingHom (A := A) (B := B))).prod
    (map (ProjectionMonoid.sndStarRingHom (A := A) (B := B)))
  let bwd := (map (ProjectionMonoid.inlStarRingHom (A := A) (B := B))).coprod
    (map (ProjectionMonoid.inrStarRingHom (A := A) (B := B)))
  { toFun := fwd, invFun := bwd,
    left_inv := fun g ↦ DFunLike.congr_fun (hom_ext (f₁ := bwd.comp fwd) (f₂ := .id _) fun z ↦ by
      simpa [fwd, bwd, ← map_add] using
        congrArg toOrderedK0 ((ProjectionMonoid.prodAddEquiv (A := A) (B := B)).left_inv z)) g,
    right_inv := fun ⟨g₁, g₂⟩ ↦ by
      have h1 : ∀ x, fwd (bwd (x, 0)) = (x, 0) := fun x ↦ DFunLike.congr_fun
        (hom_ext (f₁ := (fwd.comp bwd).comp (.inl _ _)) (f₂ := .inl _ _) fun a ↦ by
          simpa [fwd, bwd] using congrArg (Prod.map toOrderedK0 toOrderedK0)
            ((ProjectionMonoid.prodAddEquiv (A := A) (B := B)).right_inv (a, 0))) x
      have h2 : ∀ y, fwd (bwd (0, y)) = (0, y) := fun y ↦ DFunLike.congr_fun
        (hom_ext (f₁ := (fwd.comp bwd).comp (.inr _ _)) (f₂ := .inr _ _) fun b ↦ by
          simpa [fwd, bwd] using congrArg (Prod.map toOrderedK0 toOrderedK0)
            ((ProjectionMonoid.prodAddEquiv (A := A) (B := B)).right_inv (0, b))) y
      have hsplit : (g₁, g₂) = (g₁, 0) + (0, g₂) := by simp
      rw [hsplit, map_add, map_add, h1, h2]
    map_add' := fwd.map_add' }

/-- Forward evaluation formula for `OrderedK0.prodAddEquiv`. -/
@[simp, grind =] lemma prodAddEquiv_apply (g : OrderedK0 (A × B)) :
    prodAddEquiv g = (map (ProjectionMonoid.fstStarRingHom (A := A) (B := B)) g,
      map (ProjectionMonoid.sndStarRingHom (A := A) (B := B)) g) := rfl

/-- Inverse evaluation formula for `OrderedK0.prodAddEquiv`. -/
@[simp, grind =] lemma prodAddEquiv_symm_apply (gh : OrderedK0 A × OrderedK0 B) :
    prodAddEquiv.symm gh = map (ProjectionMonoid.inlStarRingHom (A := A) (B := B)) gh.1 +
      map (ProjectionMonoid.inrStarRingHom (A := A) (B := B)) gh.2 := rfl
end OrderedK0
end NonUnitalSemiring

/-! ### Unital Scale, Unit Class, Stable Finiteness, Pointedness, and Infinite Collapse -/

section UnitalSemiring
variable {A B : Type*} [Semiring A] [StarRing A] [Semiring B] [StarRing B]
variable (A) in
/-- Distinguished unit class $u_A \coloneqq [1_A]_0 \in K_0(A)$ of a unital $*$-semiring $A$. -/
def k0Unit : OrderedK0 A := toOrderedK0 (ProjectionMonoid.unitClass A)

variable (A) in
/-- Definitional equation for `StarProjection.k0Unit`. -/
lemma k0Unit_def : k0Unit A = toOrderedK0 (ProjectionMonoid.unitClass A) := rfl

/-- The distinguished unit class `k0Unit A` equals the level-$1$ class of $1_A$. -/
lemma k0Unit_eq_k0OfLevelOne_one : k0Unit A = k0OfLevelOne (1 : A) (.one A) := by
  rw [k0Unit_def, ProjectionMonoid.unitClass_eq_ofLevelOne_one, k0OfLevelOne_def, k0OfProj_def,
    ProjectionMonoid.ofLevelOne_def, MatrixProjection.ofLevelOne_def, ProjectionMonoid.ofProj_def]

/-- The distinguished unit class `k0Unit A` belongs to `positiveCone A`. -/
@[simp] lemma k0Unit_mem_positiveCone : k0Unit A ∈ positiveCone A := toOrderedK0_mem_positiveCone _

/-- The $n \times n$ identity projection has $K_0$-class $n \cdot u_A$. -/
@[simp] lemma k0OfProj_one (n : ℕ) :
    k0OfProj (1 : Matrix (Fin n) (Fin n) A) (.one _) = n • k0Unit A := by
  rw [k0OfProj_def, ProjectionMonoid.ofProj_one, map_nsmul, k0Unit_def]

variable (A) in
/-- Scale $\Sigma(A) \coloneqq \iota_A(\Sigma_{\mathcal{V}}(A)) \subseteq K_0(A)$. -/
def k0Scale : Set (OrderedK0 A) := toOrderedK0 '' ProjectionMonoid.scale A

variable (A) in
/-- Definitional equation for `StarProjection.k0Scale`. -/
lemma k0Scale_def : k0Scale A = toOrderedK0 '' ProjectionMonoid.scale A := rfl

/-- Membership characterization for `k0Scale A` via level-$1$ projections in $A$. -/
@[grind =] lemma mem_k0Scale_iff {g : OrderedK0 A} :
    g ∈ k0Scale A ↔ ∃ (p : A) (hp : IsStarProjection p), k0OfLevelOne p hp = g := by
  have heq : ∀ (p : A) (hp : IsStarProjection p),
      toOrderedK0 (ProjectionMonoid.ofLevelOne p hp) = k0OfLevelOne p hp := fun _ _ ↦ by
    rw [k0OfLevelOne_def, k0OfProj_def, ProjectionMonoid.ofLevelOne_def,
      MatrixProjection.ofLevelOne_def, ProjectionMonoid.ofProj_def]
  simp only [k0Scale_def, Set.mem_image, ProjectionMonoid.mem_scale_iff]
  exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hg⟩ ↦ ⟨p, hp, (heq p hp).symm.trans hg⟩,
    fun ⟨p, hp, hg⟩ ↦ ⟨ProjectionMonoid.ofLevelOne p hp, ⟨p, hp, rfl⟩, (heq p hp).trans hg⟩⟩

/-- The zero element lies in `k0Scale A`. -/
@[simp] lemma zero_mem_k0Scale : (0 : OrderedK0 A) ∈ k0Scale A :=
  mem_k0Scale_iff.mpr ⟨0, .zero A, k0OfLevelOne_zero⟩

/-- The distinguished unit class `k0Unit A` lies in `k0Scale A`. -/
@[simp] lemma k0Unit_mem_k0Scale : k0Unit A ∈ k0Scale A :=
  mem_k0Scale_iff.mpr ⟨1, .one A, k0Unit_eq_k0OfLevelOne_one.symm⟩

/-- Unital $*$-homomorphisms preserve the distinguished $K_0$-unit class. -/
@[simp] lemma OrderedK0.map_k0Unit {F : Type*} [FunLike F A B] [RingHomClass F A B]
    [StarHomClass F A B] (φ : F) : OrderedK0.map φ (k0Unit A) = k0Unit B := by
  rw [k0Unit_def, OrderedK0.map_toOrderedK0, ProjectionMonoid.map_unitClass, k0Unit_def]

/-- Inner unitary triviality on $K_0$: conjugation by $u \in \mathcal{U}(A)$ acts trivially. -/
theorem OrderedK0.map_innerUnitary_eq_id {F : Type*} [FunLike F A A] [NonUnitalRingHomClass F A A]
    [StarHomClass F A A] (u : unitary A) (φ : F)
    (hφ : ∀ x : A, φ x = (u : A) * x * star (u : A)) :
    OrderedK0.map φ = AddMonoidHom.id (OrderedK0 A) :=
  OrderedK0.hom_ext fun x ↦ by
    rw [OrderedK0.map_toOrderedK0, ProjectionMonoid.map_innerUnitary_eq_id u φ hφ,
      AddMonoidHom.id_apply, AddMonoidHom.id_apply]

/-- Inner unitary triviality on $K_0$ for `Unitary.conjStarAlgAut`. -/
@[simp] theorem OrderedK0.map_conjStarAlgAut {S : Type*} [SMul S A] [IsScalarTower S A A]
    [SMulCommClass S A A] (u : unitary A) :
    OrderedK0.map (Unitary.conjStarAlgAut S A u) = AddMonoidHom.id (OrderedK0 A) :=
  OrderedK0.map_innerUnitary_eq_id u _ (Unitary.conjStarAlgAut_apply u)
end UnitalSemiring

/-- A unital multiplicative $*$-type $A$ is *stably finite* if $I_n \in \mathrm{M}_n(A)$ is
Murray–von Neumann finite for every $n \in \mathbb{N}$. -/
def IsStablyFinite (A : Type*) [Mul A] [AddCommMonoid A] [One A] [Star A] : Prop :=
  ∀ n : ℕ, IsFiniteProjection (1 : Matrix (Fin n) (Fin n) A)

/-- Definitional equation for `StarProjection.IsStablyFinite`. -/
lemma isStablyFinite_def (A : Type*) [Mul A] [AddCommMonoid A] [One A] [Star A] :
    IsStablyFinite A = ∀ n : ℕ, IsFiniteProjection (1 : Matrix (Fin n) (Fin n) A) := rfl

/-- Defining equivalence for `StarProjection.IsStablyFinite`. -/
@[grind =] lemma isStablyFinite_iff {A : Type*} [Mul A] [AddCommMonoid A] [One A] [Star A] :
    IsStablyFinite A ↔ ∀ n : ℕ, IsFiniteProjection (1 : Matrix (Fin n) (Fin n) A) := Iff.rfl

/-- Every stably finite algebra is projection-finite at matrix level $n = 1$. -/
theorem IsStablyFinite.isProjectionFinite {A : Type*} [Semiring A] [StarRing A]
    (h : IsStablyFinite A) : IsProjectionFinite A := by
  refine ⟨.one A, fun q hq _ ⟨v, hv1, hvq⟩ ↦ ?_⟩
  let Q : Matrix (Fin 1) (Fin 1) A := Matrix.of fun _ _ ↦ q
  have hQ := MatrixProjection.isStarProjection_finOne hq
  have hmvn : MurrayVonNeumannEquiv (1 : Matrix (Fin 1) (Fin 1) A) Q :=
    ⟨Matrix.of fun _ _ ↦ v,
      Matrix.ext fun i j ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [Matrix.mul_apply, hv1],
      Matrix.ext fun i j ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [Q, Matrix.mul_apply, hvq]⟩
  exact congrFun (congrFun ((h 1).eq_of_projLe_of_equiv hQ (projLe_one_right Q) hmvn) 0) 0

section UnitalRing
variable {A : Type*} [Ring A] [StarRing A]
/-- Orthogonal complement decomposition $[n, p] + [n, I_n - p] = n \cdot u_{\mathcal{V}}(A)$. -/
theorem ProjectionMonoid.ofProj_add_one_sub {n : ℕ}
    (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) :
    ProjectionMonoid.ofProj p hp + ProjectionMonoid.ofProj (1 - p) hp.one_sub =
      n • ProjectionMonoid.unitClass A := by
  have hpq : p * (1 - p) = 0 := hp.mul_one_sub_self
  have hsum := ProjectionMonoid.ofProj_add_of_mul_eq_zero hp hp.one_sub hpq
  have hproj : ProjectionMonoid.ofProj (p + (1 - p)) (hp.add hp.one_sub hpq) =
      ProjectionMonoid.ofProj (1 : Matrix (Fin n) (Fin n) A) (.one _) :=
    ProjectionMonoid.ofProj_eq_ofProj_iff.mpr
      ((MatrixProjection.mk_eq_mk_iff.mpr (add_sub_cancel p 1)) ▸ StablyEquiv.refl _)
  rw [← hsum, hproj, ProjectionMonoid.ofProj_one]

private lemma nsmul_k0Unit_sub_k0OfProj_mem_positiveCone {n : ℕ}
    (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) :
    n • k0Unit A - k0OfProj p hp ∈ positiveCone A := by
  have h : k0OfProj p hp + k0OfProj (1 - p) hp.one_sub = n • k0Unit A := by
    rw [k0OfProj_def, k0OfProj_def, ← map_add, ProjectionMonoid.ofProj_add_one_sub,
      map_nsmul, k0Unit_def]
  rw [← h, add_sub_cancel_left]; exact k0OfProj_mem_positiveCone _ _

/-- Every $g \in K_0(A)$ over a unital $*$-ring equals $[n, p]_0 - [n, q]_0$ at some common size
$n \in \mathbb{N}$ and satisfies $-n u_A \le g \le n u_A$ in `k0Preorder A`. -/
theorem exists_eq_k0OfProj_sub_and_bounds (g : OrderedK0 A) :
    ∃ (n : ℕ) (p q : Matrix (Fin n) (Fin n) A)
      (hp : IsStarProjection p) (hq : IsStarProjection q),
      g = k0OfProj p hp - k0OfProj q hq ∧
        (k0Preorder A).le (-(n • k0Unit A)) g ∧ (k0Preorder A).le g (n • k0Unit A) := by
  obtain ⟨n, p, q, hp, hq, rfl⟩ := exists_eq_k0OfProj_sub_k0OfProj g
  refine ⟨n, p, q, hp, hq, rfl, ?_, ?_⟩ <;> rw [k0Preorder_le_iff]
  · rw [show k0OfProj p hp - k0OfProj q hq - -(n • k0Unit A) =
      k0OfProj p hp + (n • k0Unit A - k0OfProj q hq) by abel]
    exact (positiveCone A).add_mem (k0OfProj_mem_positiveCone p hp)
      (nsmul_k0Unit_sub_k0OfProj_mem_positiveCone q hq)
  · rw [show n • k0Unit A - (k0OfProj p hp - k0OfProj q hq) =
      (n • k0Unit A - k0OfProj p hp) + k0OfProj q hq by abel]
    exact (positiveCone A).add_mem (nsmul_k0Unit_sub_k0OfProj_mem_positiveCone p hp)
      (k0OfProj_mem_positiveCone q hq)

/-- If $A$ is stably finite and $\iota_A([n, p]) = 0$ in $K_0(A)$, then $p = 0$. -/
theorem eq_zero_of_toOrderedK0_eq_zero_of_isStablyFinite (hsf : IsStablyFinite A)
    {P : MatrixProjection A} (h0 : toOrderedK0 (ProjectionMonoid.mk P) = 0) : P.proj = 0 := by
  obtain ⟨c, hc⟩ := toOrderedK0_eq_toOrderedK0_iff.mp (h0.trans (map_zero toOrderedK0).symm)
  refine ProjectionMonoid.ind (fun S hcS ↦ ?_) c hc
  let S' := MatrixProjection.mk (1 - S.proj) S.isStarProjection.one_sub
  have hadd' : ProjectionMonoid.mk P + (ProjectionMonoid.mk S + ProjectionMonoid.mk S') =
      0 + (ProjectionMonoid.mk S + ProjectionMonoid.mk S') := by rw [← add_assoc, hcS, add_assoc]
  have hSS' : ProjectionMonoid.mk S + ProjectionMonoid.mk S' =
      ProjectionMonoid.ofProj (1 : Matrix (Fin S.size) (Fin S.size) A) (.one _) := by
    change ProjectionMonoid.ofProj S.proj S.isStarProjection +
      ProjectionMonoid.ofProj (1 - S.proj) S.isStarProjection.one_sub = _
    rw [ProjectionMonoid.ofProj_add_one_sub, ProjectionMonoid.ofProj_one]
  rw [hSS', zero_add] at hadd'
  let N := P.size + S.size
  let e₁ := Matrix.finBlockDiag P.proj (1 : Matrix (Fin S.size) (Fin S.size) A)
  let e₂ := Matrix.finBlockDiag (0 : Matrix (Fin P.size) (Fin P.size) A)
    (1 : Matrix (Fin S.size) (Fin S.size) A)
  have he₁ : IsStarProjection e₁ :=
    MatrixProjection.isStarProjection_finBlockDiag P.isStarProjection (.one _)
  have he₂ : IsStarProjection e₂ :=
    MatrixProjection.isStarProjection_finBlockDiag (.zero _) (.one _)
  have heq_cls : ProjectionMonoid.ofProj e₁ he₁ = ProjectionMonoid.ofProj e₂ he₂ := by
    calc ProjectionMonoid.ofProj e₁ he₁
        = ProjectionMonoid.mk P +
            ProjectionMonoid.ofProj (1 : Matrix (Fin S.size) (Fin S.size) A) (.one _) := rfl
      _ = ProjectionMonoid.ofProj (0 : Matrix (Fin P.size) (Fin P.size) A) (.zero _) +
            ProjectionMonoid.ofProj (1 : Matrix (Fin S.size) (Fin S.size) A) (.one _) := by
            rw [hadd', ProjectionMonoid.ofProj_zero, zero_add]
      _ = ProjectionMonoid.ofProj e₂ he₂ := rfl
  have hmvn : MurrayVonNeumannEquiv e₁ e₂ :=
    (stablyEquiv_mk_iff_murrayVonNeumannEquiv he₁ he₂).mp
      (ProjectionMonoid.ofProj_eq_ofProj_iff.mp heq_cls)
  have hle₂₁ : ProjLe e₂ e₁ := by
    rw [projLe_iff]; dsimp [e₁, e₂]; rw [Matrix.finBlockDiag_mul, zero_mul, mul_one]
  have he₁_c := he₁.one_sub
  have hp_orth : e₁ * (1 - e₁) = 0 := he₁.mul_one_sub_self
  have hq_orth : e₂ * (1 - e₁) = 0 := by rw [← hle₂₁.mul_eq, Matrix.mul_assoc, hp_orth, mul_zero]
  have hsum_mvn := hmvn.add he₁ he₁_c he₂ he₁_c hp_orth hq_orth (murrayVonNeumannEquiv_refl he₁_c)
  rw [add_sub_cancel e₁ 1] at hsum_mvn
  have hfin_eq :=
    (hsf N).eq_of_projLe_of_equiv (he₂.add he₁_c hq_orth) (projLe_one_right _) hsum_mvn
  have he₁_eq : e₁ = e₂ := by
    calc e₁ = 1 - (1 - e₁) := (sub_sub_cancel 1 e₁).symm
      _ = (e₂ + (1 - e₁)) - (1 - e₁) := by rw [hfin_eq]
      _ = e₂ := add_sub_cancel_right e₂ (1 - e₁)
  ext i j
  simpa only [e₁, e₂, Matrix.finBlockDiag_castAdd_castAdd, Matrix.zero_apply] using
    congrFun (congrFun he₁_eq (Fin.castAdd S.size i)) (Fin.castAdd S.size j)

/-- If $A$ is a stably finite unital $*$-ring, then $K_0(A)_+$ is a pointed cone. -/
theorem isPointed_positiveCone_of_isStablyFinite (hsf : IsStablyFinite A) :
    (positiveCone A).IsPointed := by
  rintro g ⟨x, rfl⟩ ⟨y, hy⟩
  refine ProjectionMonoid.ind (fun P ↦ ProjectionMonoid.ind (fun Q hPQ ↦ ?_) y) x hy
  have hsum0 : toOrderedK0 (ProjectionMonoid.mk (P.blockSum Q)) = 0 := by
    rw [ProjectionMonoid.mk_blockSum, map_add, hPQ, add_neg_cancel]
  have hproj0 := eq_zero_of_toOrderedK0_eq_zero_of_isStablyFinite hsf hsum0
  have hP0 : P.proj = 0 := Matrix.ext fun i j ↦ by
    have hentry := congrFun (congrFun hproj0 (Fin.castAdd Q.size i)) (Fin.castAdd Q.size j)
    rwa [MatrixProjection.proj_blockSum, Matrix.finBlockDiag_castAdd_castAdd] at hentry
  rw [ProjectionMonoid.mk_eq_zero_iff.mpr hP0, map_zero]

/-- Whenever `positiveCone A` is pointed, `Order.WithCone (positiveCone A)` is directed. -/
theorem isDirectedOrder_withCone_positiveCone [Fact (positiveCone A).IsPointed] :
    IsDirectedOrder (Order.WithCone (positiveCone A)) :=
  Order.WithCone.isDirectedOrder_iff.mpr exists_eq_sub_mem_positiveCone

/-- Whenever `positiveCone A` is pointed, `k0Unit A` is an order unit of
`Order.WithCone (positiveCone A)`. -/
theorem isOrderUnit_toCone_k0Unit [Fact (positiveCone A).IsPointed] :
    Order.IsOrderUnit (Order.WithCone.toCone (positiveCone A) (k0Unit A)) := by
  rw [Order.WithCone.isOrderUnit_toCone_iff]
  refine ⟨k0Unit_mem_positiveCone, fun g ↦ ?_⟩
  obtain ⟨n, _, _, _, _, _, hlo, hhi⟩ := exists_eq_k0OfProj_sub_and_bounds g
  rw [k0Preorder_le_iff] at hlo hhi
  exact ⟨n, hhi, by simpa [sub_neg_eq_add, add_comm] using hlo⟩

/-- Over any nontrivial stably finite unital $*$-ring $A$, $u_A = [1_A]_0 \ne 0$ in $K_0(A)$. -/
theorem k0Unit_ne_zero_of_isStablyFinite [Nontrivial A] (hsf : IsStablyFinite A) :
    k0Unit A ≠ 0 := fun h0 ↦ by
  let P₁ := MatrixProjection.mk (1 : Matrix (Fin 1) (Fin 1) A) (.one _)
  have hproj0 : P₁.proj = 0 := eq_zero_of_toOrderedK0_eq_zero_of_isStablyFinite hsf h0
  exact one_ne_zero (congrFun (congrFun hproj0 (0 : Fin 1)) (0 : Fin 1))

/-- Over any nontrivial stably finite unital $*$-ring $A$, `OrderedK0 A` is nontrivial. -/
theorem nontrivial_orderedK0_of_isStablyFinite [Nontrivial A] (hsf : IsStablyFinite A) :
    Nontrivial (OrderedK0 A) := ⟨k0Unit A, 0, k0Unit_ne_zero_of_isStablyFinite hsf⟩

/-- The range element $s s^*$ of an isometry $s$ ($s^* s = 1$) is a $*$-projection. -/
lemma isStarProjection_mul_star_of_star_mul_self_eq_one {s : A} (hs : star s * s = 1) :
    IsStarProjection (s * star s) :=
  ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc (star s), hs, one_mul],
   IsSelfAdjoint.mul_star_self s⟩

/-- The defect element $1 - s s^*$ of an isometry $s$ ($s^* s = 1$) is a $*$-projection. -/
lemma isStarProjection_one_sub_mul_star_of_star_mul_self_eq_one {s : A} (hs : star s * s = 1) :
    IsStarProjection (1 - s * star s) :=
  (isStarProjection_mul_star_of_star_mul_self_eq_one hs).one_sub

/-- Non-unitary isometry defect collapse: if $s^* s = 1_A$, then $[1_A - s s^*]_0 = 0$. -/
theorem k0OfLevelOne_one_sub_mul_star_eq_zero {s : A} (hs : star s * s = 1) :
    k0OfLevelOne (1 - s * star s) (isStarProjection_one_sub_mul_star_of_star_mul_self_eq_one hs) =
      0 := by
  let p := s * star s; have hp := isStarProjection_mul_star_of_star_mul_self_eq_one hs
  have heq1 : k0OfLevelOne p hp = k0Unit A :=
    (k0OfLevelOne_eq_of_murrayVonNeumannEquiv ⟨s, hs, rfl⟩).symm.trans
      k0Unit_eq_k0OfLevelOne_one.symm
  have horth : p * (1 - p) = 0 := hp.mul_one_sub_self
  have h1 : p + (1 - p) = 1 := add_sub_cancel p 1
  have hsum : k0OfLevelOne p hp + k0OfLevelOne (1 - p) hp.one_sub = k0Unit A := by
    rw [← k0OfLevelOne_add_of_mul_eq_zero hp hp.one_sub horth, k0Unit_eq_k0OfLevelOne_one]
    exact k0OfLevelOne_eq_of_murrayVonNeumannEquiv (h1.symm ▸ murrayVonNeumannEquiv_refl (.one A))
  rw [heq1] at hsum; exact add_left_cancel (hsum.trans (add_zero (k0Unit A)).symm)

/-- Cuntz-pair $K_0$-unit collapse: if $w : \mathrm{Fin}\,2 \to A$ is a Cuntz family, $u_A = 0$. -/
theorem k0Unit_eq_zero_of_isCuntzFamily {w : Fin 2 → A} (hw : StarAlgHom.IsCuntzFamily w) :
    k0Unit A = 0 := by
  let p₀ := w 0 * star (w 0); let p₁ := w 1 * star (w 1)
  have hp₀ := isStarProjection_mul_star_of_star_mul_self_eq_one (hw.star_mul_self 0)
  have hp₁ := isStarProjection_mul_star_of_star_mul_self_eq_one (hw.star_mul_self 1)
  have horth : p₀ * p₁ = 0 := by
    calc (w 0 * star (w 0)) * (w 1 * star (w 1))
        = w 0 * (star (w 0) * w 1) * star (w 1) := by simp only [mul_assoc]
      _ = 0 := by rw [hw.star_mul_of_ne (by decide), mul_zero, zero_mul]
  have hp₀_u : k0OfLevelOne p₀ hp₀ = k0Unit A :=
    (k0OfLevelOne_eq_of_murrayVonNeumannEquiv ⟨w 0, hw.star_mul_self 0, rfl⟩).symm.trans
      k0Unit_eq_k0OfLevelOne_one.symm
  have hp₁_u : k0OfLevelOne p₁ hp₁ = k0Unit A :=
    (k0OfLevelOne_eq_of_murrayVonNeumannEquiv ⟨w 1, hw.star_mul_self 1, rfl⟩).symm.trans
      k0Unit_eq_k0OfLevelOne_one.symm
  have hsum1 : p₀ + p₁ = 1 := by simpa [Fin.sum_univ_two, p₀, p₁] using hw.sum_mul_star
  have hdouble : k0Unit A + k0Unit A = k0Unit A := by
    calc k0Unit A + k0Unit A = k0OfLevelOne p₀ hp₀ + k0OfLevelOne p₁ hp₁ := by rw [hp₀_u, hp₁_u]
      _ = k0Unit A := by
          rw [← k0OfLevelOne_add_of_mul_eq_zero hp₀ hp₁ horth, k0Unit_eq_k0OfLevelOne_one]
          exact k0OfLevelOne_eq_of_murrayVonNeumannEquiv
            (hsum1.symm ▸ murrayVonNeumannEquiv_refl (.one A))
  exact add_left_cancel (hdouble.trans (add_zero (k0Unit A)).symm)

/-- Any unital $*$-ring admitting a proper isometry fails `IsProjectionFinite` and
`IsStablyFinite`. -/
theorem not_isStablyFinite_of_star_mul_self_eq_one {s : A}
    (hs : star s * s = 1) (hne : s * star s ≠ 1) :
    ¬ IsProjectionFinite A ∧ ¬ IsStablyFinite A := by
  have hnot_pf : ¬ IsProjectionFinite A := fun hpf ↦
    hne (hpf.eq_of_projLe_of_equiv (isStarProjection_mul_star_of_star_mul_self_eq_one hs)
      (projLe_one_right _) ⟨s, hs, rfl⟩)
  exact ⟨hnot_pf, fun hsf ↦ hnot_pf hsf.isProjectionFinite⟩
end UnitalRing

/-- Concrete `[Nontrivial]` infinite-projection witness on $\mathcal{B}(\ell^2(\mathbb{N}))$:
`k0Unit` vanishes, `IsStablyFinite` fails, and `1 - evenShift * star evenShift` is nonzero. -/
theorem k0Unit_lp_l2_eq_zero :
    let B := lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2
    k0Unit B = 0 ∧ ¬ IsStablyFinite B ∧ 1 - lp.evenShift * star lp.evenShift ≠ 0 := by
  intro B; have hCuntz := lp.isCuntzFamily_evenShift_oddShift
  have hs : star lp.evenShift * lp.evenShift = 1 := hCuntz.star_mul_self 0
  have hdef_ne : (1 : B) - lp.evenShift * star lp.evenShift ≠ 0 := fun h0 ↦ by
    have happ := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ u 1)
      (DFunLike.congr_fun (sub_eq_zero.mp h0) (lp.single 2 1 (1 : ℂ)))
    have hodd : (lp.evenShift * star lp.evenShift) (lp.single 2 1 (1 : ℂ)) 1 = 0 := by
      simpa using lp.evenShift_apply_two_mul_add_one (star lp.evenShift (lp.single 2 1 (1 : ℂ))) 0
    rw [one_apply_eq_self, hodd, lp.single_apply_self] at happ; exact one_ne_zero happ
  exact ⟨k0Unit_eq_zero_of_isCuntzFamily hCuntz,
    (not_isStablyFinite_of_star_mul_self_eq_one hs fun h1 ↦ hdef_ne (by rw [h1, sub_self])).2,
    hdef_ne⟩

end StarProjection

/-! ### Canonical Tracial State Pairing on $K_0(A)$ -/

namespace PositiveLinearMap
open StarProjection
section MatrixTraceSum
variable {A : Type*} [CStarAlgebra A] [PartialOrder A]
/-- Unnormalized matrix trace sum $\tau_n(X) \coloneqq \sum_{i=1}^n \tau(X_{ii}) \in \mathbb{C}$. -/
def matrixTraceSum (τ : A →ₚ[ℂ] ℂ) {n : ℕ} (X : Matrix (Fin n) (Fin n) A) : ℂ :=
  ∑ i : Fin n, τ (X i i)

/-- Definitional equation for `PositiveLinearMap.matrixTraceSum`. -/
lemma matrixTraceSum_def (τ : A →ₚ[ℂ] ℂ) {n : ℕ} (X : Matrix (Fin n) (Fin n) A) :
    matrixTraceSum τ X = ∑ i : Fin n, τ (X i i) := rfl

/-- The matrix trace sum of the zero matrix vanishes. -/
@[simp] lemma matrixTraceSum_zero (τ : A →ₚ[ℂ] ℂ) (n : ℕ) :
    matrixTraceSum τ (0 : Matrix (Fin n) (Fin n) A) = 0 := by simp [matrixTraceSum_def]

/-- The matrix trace sum of any $0 \times 0$ matrix is zero. -/
@[simp] lemma matrixTraceSum_fin_zero (τ : A →ₚ[ℂ] ℂ) (X : Matrix (Fin 0) (Fin 0) A) :
    matrixTraceSum τ X = 0 := rfl

/-- Subtracting matrices subtracts their unnormalized trace sums. -/
lemma matrixTraceSum_sub (τ : A →ₚ[ℂ] ℂ) {n : ℕ} (X Y : Matrix (Fin n) (Fin n) A) :
    matrixTraceSum τ (X - Y) = matrixTraceSum τ X - matrixTraceSum τ Y := by
  simp [matrixTraceSum_def, Finset.sum_sub_distrib]

/-- The matrix trace sum is additive on block-diagonal direct sums `Matrix.finBlockDiag`. -/
@[simp] lemma matrixTraceSum_finBlockDiag (τ : A →ₚ[ℂ] ℂ) {m n : ℕ}
    (X : Matrix (Fin m) (Fin m) A) (Y : Matrix (Fin n) (Fin n) A) :
    matrixTraceSum τ (Matrix.finBlockDiag X Y) = matrixTraceSum τ X + matrixTraceSum τ Y := by
  rw [matrixTraceSum_def, Fin.sum_univ_add]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ congrArg τ (Matrix.finBlockDiag_castAdd_castAdd X Y i i))
    (Finset.sum_congr rfl fun j _ ↦ congrArg τ (Matrix.finBlockDiag_natAdd_natAdd X Y j j))

/-- Tracial invariance of `matrixTraceSum` under `StablyEquiv`. -/
theorem IsTracialState.matrixTraceSum_eq_of_stablyEquiv
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {P Q : MatrixProjection A} (h : StablyEquiv P Q) :
    matrixTraceSum τ P.proj = matrixTraceSum τ Q.proj := by
  rcases h with ⟨V, hVP, hVQ⟩; rw [← hVP, ← hVQ, matrixTraceSum_def, matrixTraceSum_def]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ hτ.map_mul_comm (star (V i j)) (V i j)

/-- Additive monoid homomorphism $\mathcal{V}(A) \to \mathbb{R}$ sending $[n, p] \mapsto
\mathrm{Re}\,\tau_n(p)$ for a tracial state $\tau$. -/
def IsTracialState.projectionMonoidTraceHom {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    ProjectionMonoid A →+ ℝ where
  toFun := Quotient.lift (fun P : MatrixProjection A ↦ (matrixTraceSum τ P.proj).re)
    fun _ _ h ↦ congrArg Complex.re (hτ.matrixTraceSum_eq_of_stablyEquiv h)
  map_zero' := by
    change (matrixTraceSum τ (0 : Matrix (Fin 0) (Fin 0) A)).re = 0
    rw [matrixTraceSum_fin_zero, Complex.zero_re]
  map_add' x y := Quotient.inductionOn₂ x y fun P Q ↦ by
    change (matrixTraceSum τ (Matrix.finBlockDiag P.proj Q.proj)).re =
      (matrixTraceSum τ P.proj).re + (matrixTraceSum τ Q.proj).re
    rw [matrixTraceSum_finBlockDiag, Complex.add_re]

/-- Evaluation of `IsTracialState.projectionMonoidTraceHom` on a quotient class `mk P`. -/
@[simp, grind =] lemma IsTracialState.projectionMonoidTraceHom_mk {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (P : MatrixProjection A) :
    hτ.projectionMonoidTraceHom (ProjectionMonoid.mk P) = (matrixTraceSum τ P.proj).re := rfl

/-- Evaluation of `IsTracialState.projectionMonoidTraceHom` on `ProjectionMonoid.ofProj p hp`. -/
@[simp, grind =] lemma IsTracialState.projectionMonoidTraceHom_ofProj {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) {n : ℕ} (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) :
    hτ.projectionMonoidTraceHom (ProjectionMonoid.ofProj p hp) = (matrixTraceSum τ p).re := rfl

/-- Canonical real-valued $K_0$-pairing $K_0(\tau) : K_0(A) \to \mathbb{R}$ of a tracial state. -/
noncomputable def IsTracialState.k0TraceHom {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    OrderedK0 A →+ ℝ := OrderedK0.lift hτ.projectionMonoidTraceHom

/-- Definitional equation for `IsTracialState.k0TraceHom`. -/
lemma IsTracialState.k0TraceHom_def {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    hτ.k0TraceHom = OrderedK0.lift hτ.projectionMonoidTraceHom := rfl

/-- Evaluation of `IsTracialState.k0TraceHom` on `toOrderedK0 x`. -/
@[simp, grind =] lemma IsTracialState.k0TraceHom_toOrderedK0 {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (x : ProjectionMonoid A) :
    hτ.k0TraceHom (toOrderedK0 x) = hτ.projectionMonoidTraceHom x := OrderedK0.lift_toOrderedK0 _ x

/-- Evaluation of `IsTracialState.k0TraceHom` on a matrix projection class `k0OfProj p hp`. -/
@[simp, grind =] lemma IsTracialState.k0TraceHom_k0OfProj {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {n : ℕ} (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) :
    hτ.k0TraceHom (k0OfProj p hp) = (matrixTraceSum τ p).re :=
  hτ.k0TraceHom_toOrderedK0 (ProjectionMonoid.ofProj p hp)

/-- Evaluation of `IsTracialState.k0TraceHom` on a level-$1$ projection class `k0OfLevelOne`. -/
@[simp, grind =] lemma IsTracialState.k0TraceHom_k0OfLevelOne {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (p : A) (hp : IsStarProjection p) :
    hτ.k0TraceHom (k0OfLevelOne p hp) = (τ p).re := by
  rw [k0OfLevelOne_def, hτ.k0TraceHom_k0OfProj, matrixTraceSum_def, Fin.sum_univ_one]; rfl

/-- Normalization $K_0(\tau)(u_A) = 1$ for every tracial state $\tau$. -/
@[simp] theorem IsTracialState.k0TraceHom_k0Unit {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    hτ.k0TraceHom (k0Unit A) = 1 := by
  rw [k0Unit_eq_k0OfLevelOne_one, hτ.k0TraceHom_k0OfLevelOne, hτ.map_one, Complex.one_re]

/-- Existence and uniqueness of $K_0(\tau) : K_0(A) \to \mathbb{R}$ sending
$[n, p]_0 \mapsto \mathrm{Re}\,\tau_n(p)$. -/
theorem IsTracialState.existsUnique_k0TraceHom {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    ∃! f : OrderedK0 A →+ ℝ,
      ∀ (n : ℕ) (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p),
        f (k0OfProj p hp) = (matrixTraceSum τ p).re :=
  ⟨hτ.k0TraceHom, fun _ p hp ↦ hτ.k0TraceHom_k0OfProj p hp, fun _ hf ↦
    OrderedK0.hom_ext fun x ↦ ProjectionMonoid.ind (fun P ↦
      (hf P.size P.proj P.isStarProjection).trans
        (hτ.k0TraceHom_k0OfProj P.proj P.isStarProjection).symm) x⟩

section StarOrdered
variable [StarOrderedRing A]
/-- For every matrix $*$-projection $p \in \mathcal{P}(\mathrm{M}_n(A))$, $\tau_n(p) \ge 0$. -/
theorem matrixTraceSum_proj_nonneg (τ : A →ₚ[ℂ] ℂ) {n : ℕ} {p : Matrix (Fin n) (Fin n) A}
    (hp : IsStarProjection p) : 0 ≤ matrixTraceSum τ p := by
  have hp_eq : p = pᴴ * p := by
    rw [← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  rw [matrixTraceSum_def]; refine Finset.sum_nonneg fun i _ ↦ ?_
  have hdiag : p i i = ∑ k : Fin n, star (p k i) * p k i := by
    conv_lhs => rw [hp_eq]
    simp [Matrix.mul_apply]
  rw [hdiag, map_sum]
  exact Finset.sum_nonneg fun k _ ↦ map_nonneg τ (star_mul_self_nonneg (p k i))

/-- Real part $\mathrm{Re}\,\tau_n(p) \ge 0$ for every matrix $*$-projection $p$. -/
theorem matrixTraceSum_proj_re_nonneg (τ : A →ₚ[ℂ] ℂ) {n : ℕ} {p : Matrix (Fin n) (Fin n) A}
    (hp : IsStarProjection p) : 0 ≤ (matrixTraceSum τ p).re :=
  (Complex.nonneg_iff.mp (matrixTraceSum_proj_nonneg τ hp)).1

/-- Imaginary part $\mathrm{Im}\,\tau_n(p) = 0$ for every matrix $*$-projection $p$. -/
theorem matrixTraceSum_proj_im_eq_zero (τ : A →ₚ[ℂ] ℂ) {n : ℕ} {p : Matrix (Fin n) (Fin n) A}
    (hp : IsStarProjection p) : (matrixTraceSum τ p).im = 0 :=
  (Complex.nonneg_iff.mp (matrixTraceSum_proj_nonneg τ hp)).2.symm

/-- Nonnegativity of $K_0(\tau)$ on $K_0(A)_+$. -/
theorem IsTracialState.k0TraceHom_nonneg_of_mem_positiveCone {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) {g : OrderedK0 A} (hg : g ∈ positiveCone A) :
    0 ≤ hτ.k0TraceHom g := by
  obtain ⟨_, p, hp, rfl⟩ := mem_positiveCone_iff_exists_proj.mp hg
  rw [hτ.k0TraceHom_k0OfProj]; exact matrixTraceSum_proj_re_nonneg τ hp

/-- Monotonicity of $K_0(\tau)$ with respect to `k0Preorder A`. -/
theorem IsTracialState.k0TraceHom_le_of_k0Preorder {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {x y : OrderedK0 A} (hxy : (k0Preorder A).le x y) :
    hτ.k0TraceHom x ≤ hτ.k0TraceHom y := by
  rw [← sub_nonneg, ← map_sub]; exact hτ.k0TraceHom_nonneg_of_mem_positiveCone hxy

/-- Bundled normalized dimension state in `Order.DimensionState` induced by a tracial state $\tau$
whenever `positiveCone A` is pointed. -/
noncomputable def IsTracialState.k0DimensionState {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    [Fact (positiveCone A).IsPointed] :
    Order.DimensionState (Order.WithCone.toCone (positiveCone A) (k0Unit A)) :=
  ⟨{ toAddMonoidHom := hτ.k0TraceHom.comp (Order.WithCone.ofCone (positiveCone A)).toAddMonoidHom
     monotone' := fun _ _ hxy ↦
       hτ.k0TraceHom_le_of_k0Preorder (Order.WithCone.le_iff_sub_mem.mp hxy) },
   hτ.k0TraceHom_k0Unit⟩

/-- Evaluation of `IsTracialState.k0DimensionState` on `Order.WithCone.toCone` coincides with
`k0TraceHom`. -/
@[simp] lemma IsTracialState.k0DimensionState_toCone {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    [Fact (positiveCone A).IsPointed] (g : OrderedK0 A) :
    (hτ.k0DimensionState).val (Order.WithCone.toCone (positiveCone A) g) = hτ.k0TraceHom g := rfl

/-- Under a faithful positive functional $\tau$, $\mathrm{Re}\,\tau_n(p) = 0$ forces $p = 0$. -/
theorem IsFaithful.eq_zero_of_matrixTraceSum_re_eq_zero {τ : A →ₚ[ℂ] ℂ} (hf : τ.IsFaithful)
    {n : ℕ} {p : Matrix (Fin n) (Fin n) A} (hp : IsStarProjection p)
    (h0 : (matrixTraceSum τ p).re = 0) : p = 0 := by
  have hp_eq : p = pᴴ * p := by
    rw [← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  have hsum_re : ∑ i : Fin n, ∑ k : Fin n, (τ (star (p k i) * p k i)).re = 0 := by
    have h1 : matrixTraceSum τ p = ∑ i : Fin n, ∑ k : Fin n, τ (star (p k i) * p k i) := by
      rw [matrixTraceSum_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiag : p i i = ∑ k : Fin n, star (p k i) * p k i := by
        conv_lhs => rw [hp_eq]
        simp [Matrix.mul_apply]
      rw [hdiag, map_sum]
    simpa [Complex.re_sum] using (congrArg Complex.re h1).symm.trans h0
  ext k i
  have hterm : ∀ a b : Fin n, 0 ≤ τ (star (p b a) * p b a) := fun a b ↦
    map_nonneg τ (star_mul_self_nonneg (p b a))
  have hre : ∀ a b : Fin n, 0 ≤ (τ (star (p b a) * p b a)).re := fun a b ↦
    (Complex.nonneg_iff.mp (hterm a b)).1
  have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ hre a b).mp hsum_re i (Finset.mem_univ i)
  have hki_re := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hre i b).mp hi_zero k
    (Finset.mem_univ k)
  exact hf (p k i) (Complex.ext hki_re (Complex.nonneg_iff.mp (hterm i k)).2.symm)

/-- Strict positivity of $K_0(\tau)$ on nonzero matrix projections under a faithful tracial
state. -/
theorem IsTracialState.k0TraceHom_k0OfProj_pos_of_isFaithful {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hf : τ.IsFaithful) {n : ℕ} {p : Matrix (Fin n) (Fin n) A}
    (hp : IsStarProjection p) (hne : p ≠ 0) :
    0 < hτ.k0TraceHom (k0OfProj p hp) := by
  rw [hτ.k0TraceHom_k0OfProj]
  exact lt_of_le_of_ne (matrixTraceSum_proj_re_nonneg τ hp)
    fun h0 ↦ hne (hf.eq_zero_of_matrixTraceSum_re_eq_zero hp h0.symm)

/-- Every unital $C^*$-algebra admitting a faithful tracial state is stably finite. -/
theorem IsTracialState.isStablyFinite_of_isFaithful {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hf : τ.IsFaithful) : IsStablyFinite A := fun n ↦
  ⟨.one _, fun q hq _ heq ↦ by
    have htr_eq : matrixTraceSum τ (1 : Matrix (Fin n) (Fin n) A) = matrixTraceSum τ q :=
      hτ.matrixTraceSum_eq_of_stablyEquiv (P := MatrixProjection.mk 1 (.one _))
        (Q := MatrixProjection.mk q hq) heq
    have hre0 : (matrixTraceSum τ (1 - q)).re = 0 := by
      rw [matrixTraceSum_sub, htr_eq, sub_self, Complex.zero_re]
    exact (sub_eq_zero.mp (hf.eq_zero_of_matrixTraceSum_re_eq_zero hq.one_sub hre0)).symm⟩
end StarOrdered
end MatrixTraceSum
end PositiveLinearMap
