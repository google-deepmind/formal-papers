module

public import PaperLib.Analysis.OperatorAlgebraClassification.ReducedKTheory

/-!
# Non-Unital $K$-Theory via Unitizations and Normalization

Compatibility layer over `PaperLib.Analysis.OperatorAlgebraClassification.ReducedKTheory`:
identifies `NK0` and `NK1` with `NonUnitalK0` and `NonUnitalK1`, re-exports `stdScalarProj` and
its basic lemmas, and provides product/orthogonal sum homomorphisms and stabilized unitary
equivalence of projections with equal $K_0$-classes.

## Main declarations

- `CStarAlgebra.unitizationFstHom`, `CStarAlgebra.unitizationInlHom`,
  `CStarAlgebra.unitizationUnitalEquiv`: scalar augmentation, scalar inclusion, and unital
  splitting $R^{+1} \simeq_{\star a} R \times \mathbb{C}$.
- `CStarAlgebra.NK0`, `CStarAlgebra.NK0.map`, `CStarAlgebra.NK0.congr`,
  `CStarAlgebra.NK0.map_eq_of_homotopy`, `CStarAlgebra.NK0.unitalEquiv`,
  `CStarAlgebra.NK0.unitalEquiv_map`, `CStarAlgebra.NK0.nontrivial_complex`,
  `CStarAlgebra.NK0.orthogonalAddHom`: non-unital $K_0$-theory, functoriality, homotopy
  invariance, agreement with unital $K_0$, non-vacuity on $\mathbb{C}$, and orthogonal sums.
- `CStarAlgebra.NK1`, `CStarAlgebra.NK1.map`, `CStarAlgebra.NK1.congr`,
  `CStarAlgebra.NK1.map_eq_of_homotopy`, `CStarAlgebra.NK1.unitalEquiv`,
  `CStarAlgebra.NK1.unitalEquiv_map`: non-unital $K_1$-theory, functoriality, homotopy invariance,
  and agreement with unital $K_1$.
- `CStarAlgebra.exists_unitary_conj_eq_stdScalarProj_complex`,
  `CStarAlgebra.exists_normalized_nk0`, `CStarAlgebra.exists_normalized_nk1`,
  `CStarAlgebra.exists_unitary_finBlockDiag_zero_of_mvn`,
  `CStarAlgebra.exists_unitary_stabilized_of_k0OfProj_eq`: standard normalized representatives in
  `NK0` and `NK1`, and stabilized unitary equivalence of projections with equal $K_0$-classes.
-/

public section

open scoped CStarAlgebra ComplexOrder Matrix Topology

namespace CStarAlgebra

section UnitizationCore

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- The canonical scalar augmentation $\mathrm{fst} : A^{+1} \to^{\star}_1 \mathbb{C}$. -/
@[expose] def unitizationFstHom : Unitization ℂ A →⋆ₐ[ℂ] ℂ :=
  Unitization.fstStarAlgHom ℂ A

/-- The canonical scalar inclusion $\mathrm{inl} : \mathbb{C} \to^{\star}_1 A^{+1}$. -/
@[expose] def unitizationInlHom : ℂ →⋆ₐ[ℂ] Unitization ℂ A :=
  StarAlgHom.ofId ℂ (Unitization ℂ A)

/-- Evaluation formula for the scalar augmentation `unitizationFstHom A`. -/
@[simp]
theorem unitizationFstHom_apply (x : Unitization ℂ A) :
    unitizationFstHom A x = x.fst :=
  Unitization.fstStarAlgHom_apply ℂ A x

/-- Evaluation formula for the scalar inclusion `unitizationInlHom A`. -/
@[simp]
theorem unitizationInlHom_apply (c : ℂ) :
    unitizationInlHom A c = Unitization.inl c := rfl

/-- The scalar augmentation is a left inverse to the scalar inclusion. -/
@[simp]
theorem unitizationFstHom_comp_inl :
    (unitizationFstHom A).comp (unitizationInlHom A) = StarAlgHom.id ℂ ℂ :=
  fstStarAlgHom_comp_ofId A

/-- Unitized $*$-homomorphisms commute with the scalar augmentation. -/
@[simp]
theorem unitizationFstHom_comp_starMap {B : Type*} [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) :
    (unitizationFstHom B).comp (Unitization.starMap φ) = unitizationFstHom A :=
  fstStarAlgHom_comp_starMap A φ

/-- Unitized $*$-homomorphisms intertwine the scalar inclusions. -/
@[simp]
theorem starMap_comp_unitizationInlHom {B : Type*} [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) :
    (Unitization.starMap φ).comp (unitizationInlHom A) = unitizationInlHom B :=
  starMap_comp_ofId A φ

/-- For a unital $C^*$-algebra $R$, $R^{+1} \simeq_{\star a} R \times \mathbb{C}$ via
$(c, a) \mapsto (a + c \cdot 1_R, c)$. -/
@[expose] def unitizationUnitalEquiv (R : Type*) [CStarAlgebra R] :
    Unitization ℂ R ≃⋆ₐ[ℂ] R × ℂ where
  toFun x := (x.snd + algebraMap ℂ R x.fst, x.fst)
  invFun p := Unitization.inl p.2 + Unitization.inr (p.1 - algebraMap ℂ R p.2)
  left_inv x := by
    change Unitization.inl x.fst +
      Unitization.inr ((x.snd + algebraMap ℂ R x.fst) - algebraMap ℂ R x.fst) = x
    rw [add_sub_cancel_right]
    exact Unitization.inl_fst_add_inr_snd_eq x
  right_inv p := by
    ext <;> simp
  map_mul' x y := by
    ext
    · have h := congrArg Prod.fst (map_mul (Unitization.prodStarAlgEquiv ℂ R) x y)
      simpa [Unitization.prodStarAlgEquiv_apply, add_comm] using h
    · simp
  map_add' x y := by
    ext
    · have h := congrArg Prod.fst (map_add (Unitization.prodStarAlgEquiv ℂ R) x y)
      simpa [Unitization.prodStarAlgEquiv_apply, add_comm] using h
    · simp
  map_smul' c x := by
    ext
    · simp [Algebra.smul_def, mul_add]
    · simp
  map_star' x := by
    ext
    · have h := congrArg Prod.fst (map_star (Unitization.prodStarAlgEquiv ℂ R) x)
      simpa [Unitization.prodStarAlgEquiv_apply, add_comm] using h
    · simp

/-- Forward formula for the unital unitization splitting `unitizationUnitalEquiv R`. -/
@[simp]
theorem unitizationUnitalEquiv_apply {R : Type*} [CStarAlgebra R] (x : Unitization ℂ R) :
    unitizationUnitalEquiv R x = (x.snd + algebraMap ℂ R x.fst, x.fst) := rfl

/-- Inverse formula for the unital unitization splitting `(unitizationUnitalEquiv R).symm`. -/
@[simp]
theorem unitizationUnitalEquiv_symm_apply {R : Type*} [CStarAlgebra R] (p : R × ℂ) :
    (unitizationUnitalEquiv R).symm p =
      Unitization.inl p.2 + Unitization.inr (p.1 - algebraMap ℂ R p.2) := rfl

end UnitizationCore

/-- Non-unital $K_0$-group
$NK_0(A) \coloneqq \ker(K_0(\mathrm{fst}) : K_0(A^{+1}) \to K_0(\mathbb{C}))$. -/
abbrev NK0 (A : Type*) [NonUnitalCStarAlgebra A] : Type _ :=
  AddMonoidHom.ker (StarProjection.OrderedK0.map (unitizationFstHom A))

/-- Non-unital $K_1$-group $NK_1(A) \coloneqq K_1(A^{+1})$. -/
@[nolint unusedArguments]
abbrev NK1 (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Type _ :=
  K1Group (Unitization ℂ A)

/-- Helper lemma: equal projection matrices define equal $K_0$-classes. -/
lemma k0OfProj_eq_of_eq {R : Type*} [NonUnitalSemiring R] [StarRing R] {n : ℕ}
    {p q : Matrix (Fin n) (Fin n) R} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p = q) : StarProjection.k0OfProj p hp = StarProjection.k0OfProj q hq := by
  subst h; rfl

/-- Helper lemma: equal projection matrices define equal `ProjectionMonoid` classes. -/
lemma ofProj_eq_of_eq {R : Type*} [NonUnitalSemiring R] [StarRing R] {n : ℕ}
    {p q : Matrix (Fin n) (Fin n) R} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p = q) :
    StarProjection.ProjectionMonoid.ofProj p hp = StarProjection.ProjectionMonoid.ofProj q hq := by
  subst h; rfl

/-- Continuity of `t ↦ Unitization.starMap (H t) x` for a pointwise continuous path `H`. -/
lemma continuous_starMap_path {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {H : unitInterval → (A →⋆ₙₐ[ℂ] B)}
    (hcont : ∀ a : A, Continuous fun t ↦ H t a) (x : Unitization ℂ A) :
    Continuous fun t ↦ Unitization.starMap (H t) x :=
  continuous_starMap_apply A hcont x

namespace NK0

section Functoriality

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- Functorial group homomorphism $NK_0(\varphi) : NK_0(A) \to_+ NK_0(B)$. -/
@[expose] noncomputable def map (φ : A →⋆ₙₐ[ℂ] B) : NK0 A →+ NK0 B :=
  NonUnitalK0.map φ

/-- Underlying $K_0(A^{+1})$ formula for `NK0.map φ`. -/
@[simp]
theorem coe_map (φ : A →⋆ₙₐ[ℂ] B) (g : NK0 A) :
    (map φ g : StarProjection.OrderedK0 (Unitization ℂ B)) =
      StarProjection.OrderedK0.map (Unitization.starMap φ) g.val := rfl

/-- Functoriality on identities: $NK_0(\mathrm{id}_A) = \mathrm{id}_{NK_0(A)}$. -/
@[simp]
theorem map_id : map (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id (NK0 A) :=
  NonUnitalK0.map_id

/-- Functoriality of $NK_0$ under composition of non-unital $*$-homomorphisms. -/
@[simp]
theorem map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  NonUnitalK0.map_comp ψ φ

/-- Pointwise equal non-unital $*$-homomorphisms induce identical maps on $NK_0$. -/
theorem map_congr {φ ψ : A →⋆ₙₐ[ℂ] B} (h : ∀ a, φ a = ψ a) : map φ = map ψ :=
  NonUnitalK0.map_congr h

/-- Isomorphism $NK_0(A) \simeq_+ NK_0(B)$ induced by a non-unital $*$-isomorphism. -/
@[expose] noncomputable def congr (e : A ≃⋆ₐ[ℂ] B) : NK0 A ≃+ NK0 B :=
  NonUnitalK0.congr e

/-- Homotopy invariance of $NK_0$ along pointwise continuous paths of $*$-homomorphisms. -/
theorem map_eq_of_homotopy {H : unitInterval → (A →⋆ₙₐ[ℂ] B)}
    (hcont : ∀ a : A, Continuous fun t ↦ H t a) : map (H 0) = map (H 1) :=
  NonUnitalK0.map_eq_of_homotopy hcont

/-- Homotopic non-unital $*$-homomorphisms induce identical maps on $NK_0$. -/
theorem map_eq_of_homotopic {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}
    (h : HomotopicNonUnitalStarAlgHom φ₀ φ₁) : map φ₀ = map φ₁ :=
  NonUnitalK0.map_eq_of_homotopic h

/-- The zero $*$-homomorphism induces the zero map on $NK_0$. -/
@[simp]
theorem map_zero_hom : map (0 : A →⋆ₙₐ[ℂ] B) = 0 :=
  NonUnitalK0.map_zero_hom

/-- Auxiliary decomposition of $K_0(R^{+1})$ as $K_0(R) \times K_0(\mathbb{C})$ for unital $R$. -/
@[expose] noncomputable def unitalUnitizationK0Equiv (R : Type*) [CStarAlgebra R] :
    StarProjection.OrderedK0 (Unitization ℂ R) ≃+
      StarProjection.OrderedK0 R × StarProjection.OrderedK0 ℂ :=
  (StarProjection.OrderedK0.congrStarAlgEquiv (unitizationUnitalEquiv R)).trans
    (StarProjection.OrderedK0.prodAddEquiv (A := R) (B := ℂ))

/-- For any unital $C^*$-algebra $R$, $NK_0(R)$ is canonically isomorphic to `OrderedK0 R`. -/
@[expose] noncomputable def unitalEquiv (R : Type*) [CStarAlgebra R] :
    NK0 R ≃+ StarProjection.OrderedK0 R :=
  (NonUnitalK0.unitalEquiv R).symm

/-- Helper formula for `unitalEquiv`. -/
theorem unitalEquiv_apply {R : Type*} [CStarAlgebra R] (g : NK0 R) :
    unitalEquiv R g =
      StarProjection.OrderedK0.map
        (StarProjection.ProjectionMonoid.fstStarRingHom (A := R) (B := ℂ))
        (StarProjection.OrderedK0.map (unitizationUnitalEquiv R).toStarAlgHom g.val) := by
  change StarProjection.OrderedK0.map (unitizationSndEquivHom R) g.val = _
  have hcomp := orderedK0_map_comp_eq
    (StarProjection.ProjectionMonoid.fstStarRingHom (A := R) (B := ℂ))
    (unitizationUnitalEquiv R).toStarAlgHom
    (unitizationSndEquivHom R) (fun x ↦ by
      simp [unitizationUnitalEquiv_apply, unitizationSndEquivHom_apply, add_comm])
  exact (DFunLike.congr_fun hcomp g.val).symm

/-- Naturality of `NK0.unitalEquiv` with respect to unital $*$-homomorphisms. -/
theorem unitalEquiv_map {R S : Type*} [CStarAlgebra R] [CStarAlgebra S]
    (φ : R →⋆ₐ[ℂ] S) (g : NK0 R) :
    unitalEquiv S (map φ.toNonUnitalStarAlgHom g) =
      StarProjection.OrderedK0.map φ (unitalEquiv R g) := by
  have hnat := NonUnitalK0.unitalEquiv_natural φ.toNonUnitalStarAlgHom (unitalEquiv R g)
  have hinv : NonUnitalK0.unitalEquiv R (unitalEquiv R g) = g :=
    (NonUnitalK0.unitalEquiv R).apply_symm_apply g
  rw [hinv] at hnat
  have hres := congrArg (unitalEquiv S) hnat
  have heq : unitalEquiv S (NonUnitalK0.unitalEquiv S (StarProjection.OrderedK0.map φ
      (unitalEquiv R g))) = StarProjection.OrderedK0.map φ (unitalEquiv R g) :=
    (NonUnitalK0.unitalEquiv S).symm_apply_apply _
  exact hres.trans heq

/-- For a unital $C^*$-algebra $R$, `(unitalEquiv R).symm g` is the pushforward along `inr`. -/
theorem coe_unitalEquiv_symm {R : Type*} [CStarAlgebra R]
    (g : StarProjection.OrderedK0 R) :
    ((unitalEquiv R).symm g).val =
      StarProjection.OrderedK0.map (Unitization.inrNonUnitalStarAlgHom ℂ R) g :=
  rfl

end Functoriality

/-- Non-vacuity witness: $NK_0(\mathbb{C}) \simeq_+ K_0(\mathbb{C}) \simeq_+ \mathbb{Z}$ is
nontrivial. -/
theorem nontrivial_complex : Nontrivial (NK0 ℂ) :=
  nontrivial_nonUnitalK0_complex

/-- Non-unital $*$-homomorphism `fst` from a product $A \times B$. -/
@[expose] def prodFstHom (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    (A × B) →⋆ₙₐ[ℂ] A where
  toFun := Prod.fst
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Non-unital $*$-homomorphism `snd` from a product $A \times B$. -/
@[expose] def prodSndHom (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    (A × B) →⋆ₙₐ[ℂ] B where
  toFun := Prod.snd
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Non-unital $*$-homomorphism `inl : a ↦ (a, 0)` into $A \times B$. -/
@[expose] def prodInlHom (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    A →⋆ₙₐ[ℂ] A × B where
  toFun a := (a, 0)
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_star' _ := by ext <;> simp

/-- Non-unital $*$-homomorphism `inr : b ↦ (0, b)` into $A \times B$. -/
@[expose] def prodInrHom (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    B →⋆ₙₐ[ℂ] A × B where
  toFun b := (0, b)
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_star' _ := by ext <;> simp

/-- Diagonal non-unital $*$-homomorphism `a ↦ (a, a)`. -/
@[expose] def prodDiagHom (A : Type*) [NonUnitalCStarAlgebra A] : A →⋆ₙₐ[ℂ] A × A where
  toFun a := (a, a)
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

section OrthogonalSums

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Sum of two orthogonal non-unital $*$-homomorphisms $\varphi, \psi : A \to B$ as a
$*$-homomorphism from $A \times A$ into $B$. -/
@[expose] def orthogonalPairHom {φ ψ : A →⋆ₙₐ[ℂ] B} (horth : ∀ a b, φ a * ψ b = 0) :
    (A × A) →⋆ₙₐ[ℂ] B where
  toFun p := φ p.1 + ψ p.2
  map_mul' p q := by
    have hrev : ∀ a b, ψ a * φ b = 0 := fun a b ↦ by
      have h := congrArg star (horth (star b) (star a))
      simpa [star_mul, map_star] using h
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, add_mul, mul_add, horth, hrev, add_zero,
      zero_add]
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' c p := by simp [smul_add]
  map_star' p := by simp [map_star]

/-- Sum of two orthogonal non-unital $*$-homomorphisms $\varphi, \psi : A \to B$. -/
@[expose] def orthogonalAddHom {φ ψ : A →⋆ₙₐ[ℂ] B} (horth : ∀ a b, φ a * ψ b = 0) :
    A →⋆ₙₐ[ℂ] B :=
  (orthogonalPairHom horth).comp (prodDiagHom A)

/-- Definitional unfolding of `NK0.orthogonalAddHom`. -/
lemma orthogonalAddHom_def {φ ψ : A →⋆ₙₐ[ℂ] B} (horth : ∀ a b, φ a * ψ b = 0) :
    orthogonalAddHom horth = (orthogonalPairHom horth).comp (prodDiagHom A) := rfl

/-- Evaluation formula for the orthogonal sum `NK0.orthogonalAddHom horth`. -/
@[simp]
theorem orthogonalAddHom_apply {φ ψ : A →⋆ₙₐ[ℂ] B}
    (horth : ∀ a b, φ a * ψ b = 0) (a : A) :
    orthogonalAddHom horth a = φ a + ψ a := rfl

end OrthogonalSums

end NK0

namespace NK1

section Functoriality

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- Functorial group homomorphism $NK_1(\varphi) : NK_1(A) \to_+ NK_1(B)$. -/
@[expose] noncomputable def map (φ : A →⋆ₙₐ[ℂ] B) : NK1 A →+ NK1 B :=
  NonUnitalK1.map φ

/-- Functoriality on identities: $NK_1(\mathrm{id}_A) = \mathrm{id}_{NK_1(A)}$. -/
@[simp]
theorem map_id : map (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id (NK1 A) :=
  NonUnitalK1.map_id

/-- Functoriality of $NK_1$ under composition of non-unital $*$-homomorphisms. -/
@[simp]
theorem map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  NonUnitalK1.map_comp ψ φ

/-- Pointwise equal non-unital $*$-homomorphisms induce identical maps on $NK_1$. -/
theorem map_congr {φ ψ : A →⋆ₙₐ[ℂ] B} (h : ∀ a, φ a = ψ a) : map φ = map ψ :=
  NonUnitalK1.map_congr h

/-- Isomorphism $NK_1(A) \simeq_+ NK_1(B)$ induced by a non-unital $*$-isomorphism. -/
@[expose] noncomputable def congr (e : A ≃⋆ₐ[ℂ] B) : NK1 A ≃+ NK1 B :=
  NonUnitalK1.congr e

/-- Homotopy invariance of $NK_1$. -/
theorem map_eq_of_homotopy {H : unitInterval → (A →⋆ₙₐ[ℂ] B)}
    (hcont : ∀ a : A, Continuous fun t ↦ H t a) : map (H 0) = map (H 1) :=
  NonUnitalK1.map_eq_of_homotopy hcont

/-- Homotopic non-unital $*$-homomorphisms induce identical maps on $NK_1$. -/
theorem map_eq_of_homotopic {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}
    (h : HomotopicNonUnitalStarAlgHom φ₀ φ₁) : map φ₀ = map φ₁ :=
  NonUnitalK1.map_eq_of_homotopic h

/-- The zero $*$-homomorphism induces the zero map on $NK_1$. -/
@[simp]
theorem map_zero_hom : map (0 : A →⋆ₙₐ[ℂ] B) = 0 :=
  NonUnitalK1.map_zero_hom

/-- Auxiliary decomposition of $NK_1(R)$ as $K_1(R) \times K_1(\mathbb{C})$ for unital $R$. -/
@[expose] noncomputable def unitalUnitizationK1Equiv (R : Type*)
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] :
    NK1 R ≃+ K1Group R × K1Group ℂ :=
  (K1Group.congr (unitizationUnitalEquiv R)).trans (K1Group.prodAddEquiv (A := R) (B := ℂ))

/-- For any unital $C^*$-algebra $R$, $NK_1(R) \simeq_+ K_1(R)$. -/
@[expose] noncomputable def unitalEquiv (R : Type*) [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] :
    NK1 R ≃+ K1Group R where
  toFun x := (unitalUnitizationK1Equiv R x).1
  invFun y := (unitalUnitizationK1Equiv R).symm (y, 0)
  left_inv x := by
    dsimp only
    have h2 : (unitalUnitizationK1Equiv R x).2 = 0 :=
      NonUnitalK1.k1Group_complex_eq_zero _
    rw [show ((unitalUnitizationK1Equiv R x).1, (0 : K1Group ℂ)) =
        unitalUnitizationK1Equiv R x from Prod.ext rfl h2.symm,
      (unitalUnitizationK1Equiv R).symm_apply_apply]
  right_inv y := by
    dsimp only
    rw [(unitalUnitizationK1Equiv R).apply_symm_apply]
  map_add' x y := by
    rw [map_add]; rfl

private lemma unitalEquiv_eq_nonUnitalK1 {T : Type*} [CStarAlgebra T] [PartialOrder T]
    [StarOrderedRing T] (z : NK1 T) :
    unitalEquiv T z = NonUnitalK1.unitalEquiv T z := by
  have hfst : (StarAlgHom.fst ℂ T ℂ).comp (unitizationUnitalEquiv T).toStarAlgHom =
      unitizationSndEquivHom T := by
    refine Unitization.starAlgHom_ext ?_
    ext a
    simp [unitizationUnitalEquiv_apply]
  let y : NonUnitalK1 T := z
  change (K1Group.prodAddEquiv (K1Group.map (unitizationUnitalEquiv T).toStarAlgHom z)).1 =
    NonUnitalK1.unitalEquiv T y
  rw [K1Group.prodAddEquiv_apply]
  dsimp only
  rw [← AddMonoidHom.comp_apply, ← K1Group.map_comp, hfst, NonUnitalK1.unitalEquiv_apply T y]
  rfl

/-- Naturality of `NK1.unitalEquiv` with respect to unital $*$-homomorphisms. -/
theorem unitalEquiv_map {R S : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    [CStarAlgebra S] [PartialOrder S] [StarOrderedRing S]
    (φ : R →⋆ₐ[ℂ] S) (x : NK1 R) :
    unitalEquiv S (map φ.toNonUnitalStarAlgHom x) =
      K1Group.map φ (unitalEquiv R x) := by
  rw [unitalEquiv_eq_nonUnitalK1, unitalEquiv_eq_nonUnitalK1]
  exact NonUnitalK1.unitalEquiv_natural φ x

end Functoriality

end NK1

/-! ### Normalization and Unitary Equivalence in Unitizations -/

section Normalization

/-- Every complex matrix projection $r \in \mathrm{M}_n(\mathbb{C})$ of trace $k \le n$ is
unitarily equivalent in $\mathrm{M}_n(\mathbb{C})$ to `stdScalarProj ℂ n k`. -/
lemma exists_unitary_conj_eq_stdScalarProj_complex {n k : ℕ}
    (r : Matrix (Fin n) (Fin n) ℂ) (hr : IsStarProjection r)
    (htr : r.trace = (k : ℂ)) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Uᴴ * r * U = stdScalarProj ℂ n k :=
  exists_unitary_conj_eq_scalarProjComplex r hr htr

/-- Every element of `NK0 A` has a standard normalized representative
`[p] - [stdScalarProj (Unitization ℂ A) (2 * n) n]` with scalar part
`stdScalarProj ℂ (2 * n) n`. -/
theorem exists_normalized_nk0 {A : Type*} [NonUnitalCStarAlgebra A] (g : NK0 A) :
    ∃ (n : ℕ) (p : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A))
      (hp : IsStarProjection p),
      p.map (unitizationFstHom A) = stdScalarProj ℂ (n + n) n ∧
      g.val = StarProjection.k0OfProj p hp -
        StarProjection.k0OfProj (stdScalarProj (Unitization ℂ A) (n + n) n)
          (isStarProjection_stdScalarProj _ _ _) := by
  obtain ⟨n, p, hp, hfst, hg⟩ := NonUnitalK0.exists_balanced_standard_rep g
  refine ⟨n, p, hp, hfst, ?_⟩
  rw [show g.val = NonUnitalK0.val g from rfl, hg]
  congr 1
  exact k0OfProj_eq_of_eq _ (isStarProjection_stdScalarProj _ _ _)
    (map_stdScalarProj (unitizationInlHom A) (n + n) n)

/-- Every element of `NK1 A` is represented by a matrix unitary with scalar part `1`. -/
theorem exists_normalized_nk1 {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (x : NK1 A) :
    ∃ (n : ℕ) (u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ A))),
      mapMatrixUnitary n (unitizationFstHom A) u = 1 ∧ x = k1OfUnitary u :=
  NonUnitalK1.exists_unitary_fst_eq_one x

/-- In a unital $C^*$-algebra $R$, Murray–von Neumann equivalence of $n \times n$ projections
implies unitary equivalence of $p \oplus 0_n$ and $q \oplus 0_n$ in $\mathrm{M}_{2n}(R)$. -/
lemma exists_unitary_finBlockDiag_zero_of_mvn {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {n : ℕ}
    {p q : Matrix (Fin n) (Fin n) R} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : StarProjection.MurrayVonNeumannEquiv p q) :
    ∃ u : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) R),
      CStarMatrix.ofMatrix.symm u.val * Matrix.finBlockDiag p (0 : Matrix (Fin n) (Fin n) R) *
        (CStarMatrix.ofMatrix.symm u.val)ᴴ =
        Matrix.finBlockDiag q (0 : Matrix (Fin n) (Fin n) R) := by
  rcases h with ⟨v, hvp, hvq⟩
  let V : CStarMatrix (Fin n) (Fin n) R := CStarMatrix.ofMatrix v
  let P : CStarMatrix (Fin n) (Fin n) R := CStarMatrix.ofMatrix p
  let Q : CStarMatrix (Fin n) (Fin n) R := CStarMatrix.ofMatrix q
  have hVP : star V * V = P := by
    apply CStarMatrix.ofMatrix.symm.injective
    simpa [V, P, CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
      ← Matrix.star_eq_conjTranspose] using hvp
  have hVQ : V * star V = Q := by
    apply CStarMatrix.ofMatrix.symm.injective
    simpa [V, Q, CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
      ← Matrix.star_eq_conjTranspose] using hvq
  have hP_proj : IsStarProjection P :=
    hp.map (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := R))
  have hQ_proj : IsStarProjection Q :=
    hq.map (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := R))
  have hV_one_sub_P : V * (1 - P) = 0 := by
    have h0 : star (V * (1 - P)) * (V * (1 - P)) = 0 := by
      rw [star_mul, hP_proj.one_sub.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star V), hVP,
        mul_sub, mul_one, hP_proj.isIdempotentElem.eq, sub_self, mul_zero]
    have hn : ‖V * (1 - P)‖ * ‖V * (1 - P)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
  have hone_sub_Q_V : (1 - Q) * V = 0 := by
    have h0 : (1 - Q) * V * star ((1 - Q) * V) = 0 := by
      rw [star_mul, hQ_proj.one_sub.isSelfAdjoint.star_eq, ← mul_assoc ((1 -
          Q) * V), mul_assoc (1 - Q),
        hVQ, sub_mul, one_mul, hQ_proj.isIdempotentElem.eq, sub_self, zero_mul]
    have hn : ‖(1 - Q) * V‖ * ‖(1 - Q) * V‖ = 0 := by
      rw [← CStarRing.norm_self_mul_star, h0, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
  have hv_1p : v * (1 - p) = 0 := by
    have := congrArg (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := R)).symm hV_one_sub_P
    rw [map_mul, map_sub, map_one, map_zero] at this
    exact this
  have h1q_v : (1 - q) * v = 0 := by
    have := congrArg (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := R)).symm hone_sub_Q_V
    rw [map_mul, map_sub, map_one, map_zero] at this
    exact this
  have h1p_star : (1 - p)ᴴ = 1 - p := by
    rw [← Matrix.star_eq_conjTranspose]; exact hp.one_sub.isSelfAdjoint.star_eq
  have h1q_star : (1 - q)ᴴ = 1 - q := by
    rw [← Matrix.star_eq_conjTranspose]; exact hq.one_sub.isSelfAdjoint.star_eq
  have h1p_vs : (1 - p) * vᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hv_1p
    simpa [Matrix.conjTranspose_mul, h1p_star] using h
  have hvs_1q : vᴴ * (1 - q) = 0 := by
    have h := congrArg Matrix.conjTranspose h1q_v
    simpa [Matrix.conjTranspose_mul, h1q_star] using h
  have hvp' : vᴴ * v = p := by simpa [Matrix.star_eq_conjTranspose] using hvp
  have hvq' : v * vᴴ = q := by simpa [Matrix.star_eq_conjTranspose] using hvq
  let e := finSumFinEquiv (m := n) (n := n)
  let uMat : Matrix (Fin (n + n)) (Fin (n + n)) R :=
    (Matrix.fromBlocks v (1 - q) (1 - p) vᴴ).submatrix e.symm e.symm
  have hu_star : uMatᴴ = (Matrix.fromBlocks vᴴ (1 - p) (1 - q) v).submatrix e.symm e.symm := by
    dsimp [uMat]
    rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_conjTranspose, h1p_star, h1q_star]
  have hmul_sub : ∀ (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R),
      M.submatrix e.symm e.symm * N.submatrix e.symm e.symm = (M * N).submatrix e.symm e.symm :=
    fun M N ↦ (Matrix.submatrix_mul M N e.symm e.symm e.symm e.symm.bijective).symm
  have hul : uMatᴴ * uMat = 1 := by
    rw [hu_star]; dsimp [uMat]
    rw [hmul_sub, Matrix.fromBlocks_multiply, hvp', hvq',
      hp.one_sub.isIdempotentElem.eq, hq.one_sub.isIdempotentElem.eq, hvs_1q, h1p_vs, h1q_v, hv_1p,
      add_sub_cancel, sub_add_cancel, add_zero, Matrix.fromBlocks_one]
    exact Matrix.submatrix_one_equiv e.symm
  have hur : uMat * uMatᴴ = 1 := by
    rw [hu_star]; dsimp [uMat]
    rw [hmul_sub, Matrix.fromBlocks_multiply, hvp', hvq',
      hp.one_sub.isIdempotentElem.eq, hq.one_sub.isIdempotentElem.eq, hvs_1q, h1p_vs, h1q_v, hv_1p,
      add_sub_cancel, sub_add_cancel, add_zero, Matrix.fromBlocks_one]
    exact Matrix.submatrix_one_equiv e.symm
  refine ⟨⟨CStarMatrix.ofMatrix uMat,
    ⟨by apply CStarMatrix.ofMatrix.symm.injective
        change uMatᴴ * uMat = 1; exact hul,
     by apply CStarMatrix.ofMatrix.symm.injective
        change uMat * uMatᴴ = 1; exact hur⟩⟩, ?_⟩
  change uMat * Matrix.finBlockDiag p 0 * uMatᴴ = Matrix.finBlockDiag q 0
  have hbd : ∀ (x : Matrix (Fin n) (Fin n) R),
      Matrix.finBlockDiag x (0 : Matrix (Fin n) (Fin n) R) =
        (Matrix.fromBlocks x 0 0 0).submatrix e.symm e.symm := fun x ↦ by
    ext i j
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd]; rfl
    · rw [Matrix.finBlockDiag_castAdd_natAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]; rfl
    · rw [Matrix.finBlockDiag_natAdd_castAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd]; rfl
    · rw [Matrix.finBlockDiag_natAdd_natAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]; rfl
  rw [hbd p, hbd q, hu_star]
  dsimp [uMat]
  rw [hmul_sub, hmul_sub, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have h1p_p : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self]
  have hvp_eq : v * p = v := by
    have := congrArg (· + v * p) hv_1p
    rw [mul_sub, mul_one, sub_add_cancel, zero_add] at this
    exact this.symm
  simp only [mul_zero, zero_mul, add_zero, h1p_p, hvp_eq, hvq', hv_1p]

/-- Two $n \times n$ projections in a unital $C^*$-algebra $R$ have equal $K_0$-classes iff
after adding a common identity block $1_k$ and zero-padding to size $2(n + k)$, they are
unitarily equivalent in $\mathrm{M}_{2(n + k)}(R)$. -/
theorem exists_unitary_stabilized_of_k0OfProj_eq {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {n : ℕ}
    {p q : Matrix (Fin n) (Fin n) R} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : StarProjection.k0OfProj p hp = StarProjection.k0OfProj q hq) :
    ∃ (k : ℕ) (u : unitary (CStarMatrix (Fin ((n + k) + (n + k)))
      (Fin ((n + k) + (n + k))) R)),
      let P := Matrix.finBlockDiag
        (Matrix.finBlockDiag p (1 : Matrix (Fin k) (Fin k) R))
        (0 : Matrix (Fin (n + k)) (Fin (n + k)) R)
      let Q := Matrix.finBlockDiag
        (Matrix.finBlockDiag q (1 : Matrix (Fin k) (Fin k) R))
        (0 : Matrix (Fin (n + k)) (Fin (n + k)) R)
      CStarMatrix.ofMatrix.symm u.val * P * (CStarMatrix.ofMatrix.symm u.val)ᴴ = Q := by
  obtain ⟨z, hz⟩ := StarProjection.toOrderedK0_eq_toOrderedK0_iff.mp h
  refine StarProjection.ProjectionMonoid.ind (fun Z hzZ ↦ ?_) z hz
  let k := Z.size
  let Zc : StarProjection.MatrixProjection R :=
    StarProjection.MatrixProjection.mk (1 - Z.proj) Z.isStarProjection.one_sub
  have hZ_sum : StarProjection.ProjectionMonoid.mk Z + StarProjection.ProjectionMonoid.mk Zc =
      StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin k) (Fin k) R) (.one _) := by
    have hmul : Z.proj * (1 - Z.proj) = 0 := by
      rw [mul_sub, mul_one, Z.isStarProjection.isIdempotentElem.eq, sub_self]
    change StarProjection.ProjectionMonoid.ofProj Z.proj Z.isStarProjection +
        StarProjection.ProjectionMonoid.ofProj (1 - Z.proj) Z.isStarProjection.one_sub = _
    rw [← StarProjection.ProjectionMonoid.ofProj_add_of_mul_eq_zero Z.isStarProjection
      Z.isStarProjection.one_sub hmul]
    exact ofProj_eq_of_eq _ (.one _) (add_sub_cancel Z.proj 1)
  have h1k : StarProjection.ProjectionMonoid.ofProj p hp +
        StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin k) (Fin k) R) (.one _) =
      StarProjection.ProjectionMonoid.ofProj q hq +
        StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin k) (Fin k) R) (.one _) := by
    rw [← hZ_sum, ← add_assoc, ← add_assoc, hzZ]
  have hst : StarProjection.StablyEquiv
      (StarProjection.MatrixProjection.mk (Matrix.finBlockDiag p (1 : Matrix (Fin k) (Fin k) R))
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp (.one _)))
      (StarProjection.MatrixProjection.mk (Matrix.finBlockDiag q (1 : Matrix (Fin k) (Fin k) R))
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hq (.one _))) :=
    StarProjection.ProjectionMonoid.ofProj_eq_ofProj_iff.mp h1k
  rcases hst with ⟨v, hvp, hvq⟩
  let v' : Matrix (Fin (n + k)) (Fin (n + k)) R := v
  have hmvn : StarProjection.MurrayVonNeumannEquiv
      (Matrix.finBlockDiag p (1 : Matrix (Fin k) (Fin k) R))
      (Matrix.finBlockDiag q (1 : Matrix (Fin k) (Fin k) R)) :=
    ⟨v', by change v'ᴴ * v' = _; exact hvp, by change v' * v'ᴴ = _; exact hvq⟩
  obtain ⟨u, hu⟩ := exists_unitary_finBlockDiag_zero_of_mvn
    (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp (.one _))
    (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hq (.one _))
    hmvn
  exact ⟨k, u, hu⟩

end Normalization

end CStarAlgebra
